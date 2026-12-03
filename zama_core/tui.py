"""Shipping 1:1 parity live terminal TUI for Zama (Python stdlib, zero external deps).

Displays:
- Exact Shipping 2-line header + desk status + verbatim state + bottleneck + last PR
- Side-by-side / two-column layout:
  * Main: animated 5-stage pipeline (`gen > queue > check > submit > pr`) with family, k,
    elapsed vs typical (>2x red), machine/slot, RAM, staged counter, and human event log
    with duplicate collapsing and optional decrypt glitch animation
  * Side: `root@mini:~# top` and `root@air:~# top` (CPU sparklines, Activity Monitor RAM +
    compressed + swap bars, top process breakdown), `./scoreboard --last 60m` (5-min PR bins
    sparkline, timing p50, funnel), and `./gaprace --last 60m` (GitHub PRs vs rivals)
- Interactive hotkeys: [q] quit · [s] sleep/wake · [a] start · [k] stop · [n] wave alerts ·
  [v] noise · [c] calm effects · [e] export JSONL
"""
from __future__ import annotations

import collections
import dataclasses
import datetime
import json
import os
import re
import select
import shutil
import subprocess
import sys
import termios
import threading
import time
import tty
import urllib.request
from pathlib import Path
from typing import Any

from .config import Config
from .fleet import parse_fleet_spec
from .ledger import Ledger
from .registry import SolverRegistry
from .status import (
    compute_verbatim_status,
    is_wave_notify_enabled,
    read_last_wave_alert,
    read_runtime_status,
    set_wave_notify_enabled,
)
from .vigia import is_stealth, set_stealth
from .watch import ensure_supervisor_running, is_supervisor_running, stop_supervisor

# Exact Shipping 256-color palette
RST = "\x1b[0m"
BLD = "\x1b[1m"
W = "\x1b[38;5;253m"
G = "\x1b[38;5;245m"
D = "\x1b[38;5;239m"
R = "\x1b[38;5;160m"
RB = "\x1b[38;5;196m"
OK = "\x1b[38;5;42m"
AM = "\x1b[38;5;214m"
PC = "\x1b[38;5;81m"
SPIN = ("⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏")
STAGES = ("gen", "queue", "check", "submit", "pr")
_ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
_SPARK_B = "▁▂▃▄▅▆▇█"
_BINS_B = "▂▃▄▅▆▇█"
_GLITCH = "01<>/\\|#%&*+=?"

_PROBE_CMD = (
    "vm_stat; echo @@S; sysctl -n hw.ncpu hw.memsize vm.loadavg vm.swapusage; "
    "echo @@P; ps -Awwxo pid=,ppid=,pcpu=,rss=,etime=,command="
)

ACTIVE_TTL_SECS = 150.0
DONE_TTL_SECS = 600.0
TERMINAL_STATUSES = frozenset({
    "verified", "submitted", "staged", "pr_exists", "lean_fail", "lint_fail", "solver_fail",
    "submit_fail", "hypothesis_failed", "registered", "killed", "would_kill",
})
PHASE_INDEX = {
    "gen": 0, "solve": 0,
    "queue": 1,
    "check": 2, "lean": 2,
    "submit": 3,
    "pr": 4, "done": 4, "staged": 4,
}


# ---------- Host telemetry (exact Shipping probe parser) ----------
@dataclasses.dataclass
class ProcInfo:
    pid: int
    ppid: int
    cpu: float
    rss_kb: int
    et: int
    cmd: str


@dataclasses.dataclass
class HostTelemetry:
    ok: bool = False
    at: float = 0.0
    ncpu: float = 1.0
    mem: int = 0
    used: int = 0
    compr: int = 0
    swap_mb: float = 0.0
    load: str = "0.00"
    cpu: float = 0.0
    procs: list[ProcInfo] = dataclasses.field(default_factory=list)
    hist: collections.deque[float] = dataclasses.field(default_factory=lambda: collections.deque(maxlen=120))


def _etime_s(s: str) -> int:
    try:
        if "-" in s:
            d_s, rest = s.split("-", 1)
            d = int(d_s)
        else:
            d, rest = 0, s
        parts = [int(x) for x in rest.split(":")]
        while len(parts) < 3:
            parts.insert(0, 0)
        return d * 86400 + parts[0] * 3600 + parts[1] * 60 + parts[2]
    except Exception:
        return 0


def parse_probe_block(block: str, h: HostTelemetry) -> None:
    """Parse Shipping's vm_stat / sysctl / ps probe output into HostTelemetry."""
    def _cut(s: str, marker: str) -> tuple[str, str]:
        pat = f"\n{marker}\n"
        idx = s.find(pat)
        if idx >= 0:
            return s[:idx], s[idx + len(pat):]
        return s, ""

    b = "\n" + block
    vm, rest = _cut(b, "@@S")
    sy, rest = _cut(rest, "@@P")
    ps_txt, _ = _cut("\n" + rest, "@@L")

    page = 16384
    kv: dict[str, int] = {}
    for line in vm.splitlines():
        if "page size of " in line:
            m = re.search(r"page size of (\d+)", line)
            if m:
                page = int(m.group(1))
        if ":" in line:
            k, v = line.split(":", 1)
            v_clean = v.strip().rstrip(".")
            if v_clean.isdigit():
                kv[k.strip().strip('"')] = int(v_clean)
    h.compr = kv.get("Pages occupied by compressor", 0) * page
    anon = max(0, kv.get("Anonymous pages", 0) - kv.get("Pages purgeable", 0))
    wired = kv.get("Pages wired down", 0)
    h.used = (anon + wired) * page + h.compr

    sl = [ln.strip() for ln in sy.splitlines() if ln.strip()]
    if len(sl) >= 4:
        try:
            h.ncpu = max(1.0, float(sl[0]))
        except ValueError:
            pass
        try:
            h.mem = int(sl[1])
        except ValueError:
            pass
        ld = sl[2].strip("{} ").split()
        if ld:
            h.load = ld[0]
        sw_parts = sl[3].split()
        if len(sw_parts) >= 6:
            try:
                h.swap_mb = float(sw_parts[5].rstrip("MGK")) * (1024.0 if sw_parts[5].endswith("G") else 1.0)
            except ValueError:
                pass

    procs: list[ProcInfo] = []
    for line in ps_txt.splitlines():
        parts = line.split(None, 5)
        if len(parts) < 6:
            continue
        cmd = parts[5]
        if "@@END" in cmd:
            continue
        try:
            procs.append(ProcInfo(
                pid=int(parts[0]),
                ppid=int(parts[1]),
                cpu=float(parts[2]),
                rss_kb=int(parts[3]),
                et=_etime_s(parts[4]),
                cmd=cmd,
            ))
        except ValueError:
            continue
    h.procs = procs
    h.cpu = min(100.0, sum(p.cpu for p in procs) / max(1.0, h.ncpu))
    h.hist.append(h.cpu)
    h.ok = True
    h.at = time.monotonic()


def _proc_name(cmd: str) -> str:
    first = (cmd.split(None, 1)[0] if cmd else "")
    base = first.rsplit("/", 1)[-1]
    if base.startswith(("Python", "python")):
        return "python"
    if "/sol/orc/" in first or "/orc/" in first:
        return "oracle"
    if base.startswith("Google") or "Chrome" in first:
        return "chrome"
    return base[:14]


def _extract_unit_from_cmd(cmd: str) -> str:
    m = re.search(r"\b[LV][-_]([a-z]+)[-_](\d+)\b", cmd)
    return f"L-{m.group(1)}-{m.group(2)}" if m else ""


def _proc_rss_by_unit(hosts: list[HostTelemetry]) -> dict[str, tuple[int, int]]:
    """Return {unit_id: (rss_mb, worker_count)} from live Mini + Air process tables."""
    out: dict[str, tuple[int, int]] = {}
    for h in hosts:
        if not h.ok:
            continue
        idx = {p.pid: p for p in h.procs}
        for p in h.procs:
            uid = _extract_unit_from_cmd(p.cmd)
            cur = p.ppid
            steps = 0
            while not uid and cur > 1 and steps < 6:
                parent = idx.get(cur)
                if not parent:
                    break
                uid = _extract_unit_from_cmd(parent.cmd)
                cur = parent.ppid
                steps += 1
            if not uid:
                continue
            prev_mb, prev_cnt = out.get(uid, (0, 0))
            out[uid] = (prev_mb + p.rss_kb // 1024, prev_cnt + 1)
    return out


class _LiveMonitors:
    """Background daemon threads mirroring Shipping's non-blocking telemetry architecture."""

    def __init__(self, cfg: Config) -> None:
        self.cfg = cfg
        self.stop_ev = threading.Event()
        self.lock = threading.Lock()
        self.mini = HostTelemetry()
        self.air = HostTelemetry()
        self.air_label = ""
        self.air_target = ""
        self.desk_issuing = "checking"
        self.desk_offerable = 0
        self.gh_prs: list[dict[str, Any]] = []
        self.gh_ok = False
        self.rivals: dict[str, float] = {}

        nodes = parse_fleet_spec(cfg.fleet_spec, cfg.remote_worker)
        remote = [n for n in nodes if not n.is_local]
        if remote:
            self.air_label = "air"
            self.air_target = remote[0].target
            self._air_ssh_args = remote[0].ssh_args()
        else:
            self._air_ssh_args = []

    def start(self) -> None:
        threading.Thread(target=self._loop_mini, daemon=True, name="tui-mini").start()
        if self.air_target:
            threading.Thread(target=self._loop_air, daemon=True, name="tui-air").start()
        threading.Thread(target=self._loop_desk, daemon=True, name="tui-desk").start()
        threading.Thread(target=self._loop_gh, daemon=True, name="tui-gh").start()

    def stop(self) -> None:
        self.stop_ev.set()

    def _loop_mini(self) -> None:
        while not self.stop_ev.is_set():
            try:
                out = subprocess.check_output(["/bin/sh", "-c", _PROBE_CMD], text=True, timeout=4, stderr=subprocess.DEVNULL)
                with self.lock:
                    parse_probe_block(out, self.mini)
            except Exception:
                with self.lock:
                    self.mini.ok = False
            self.stop_ev.wait(1.0)

    def _loop_air(self) -> None:
        ssh_cmd = [*self._air_ssh_args, _PROBE_CMD]
        while not self.stop_ev.is_set():
            try:
                out = subprocess.check_output(ssh_cmd, text=True, timeout=7, stderr=subprocess.DEVNULL)
                with self.lock:
                    parse_probe_block(out, self.air)
            except Exception:
                with self.lock:
                    self.air.ok = False
            self.stop_ev.wait(2.0)

    def _loop_desk(self) -> None:
        while not self.stop_ev.is_set():
            try:
                req = urllib.request.Request(self.cfg.board_url, headers={"User-Agent": "zama-tui"})
                with urllib.request.urlopen(req, timeout=10) as resp:
                    d = json.loads(resp.read().decode("utf-8", errors="replace"))
                rows = d if isinstance(d, list) else d.get("gaps", d.get("rows", []))
                iss = (d.get("issuing") if isinstance(d, dict) else None) or "open"
                off = sum(1 for g in rows if isinstance(g, dict) and g.get("offerable") is True)
                with self.lock:
                    self.desk_issuing = str(iss)
                    self.desk_offerable = off
            except Exception:
                with self.lock:
                    self.desk_issuing = "unreachable"
            self.stop_ev.wait(15.0)

    def _loop_gh(self) -> None:
        handle = self.cfg.pnp_handle or "Caliko06"
        q = (
            f'query={{ search(query:"repo:open-goat/pequalnp-proofs is:pr author:{handle} sort:created-desc", '
            'type:ISSUE, first:100){ nodes{ ... on PullRequest { number createdAt state title '
            'commits(last:1){nodes{commit{author{name}}}} } } } }'
        )
        claimed_p = Path(os.environ.get("ZAMA_CLAIMED_FILE") or "~/pequalnp-auto/pipeline/claimed.txt").expanduser()
        while not self.stop_ev.is_set():
            # Load rivals map if available
            rivals: dict[str, float] = {}
            if claimed_p.is_file():
                try:
                    for line in claimed_p.read_text(encoding="utf-8", errors="ignore").splitlines():
                        parts = line.split()
                        if len(parts) >= 2:
                            u, ts = parts[0], float(parts[1])
                            if u not in rivals or ts < rivals[u]:
                                rivals[u] = ts
                except Exception:
                    pass
            try:
                gh_bin = shutil.which("gh") or "/opt/homebrew/bin/gh"
                out = subprocess.check_output(
                    [gh_bin, "api", "graphql", "-f", q],
                    text=True, timeout=12, stderr=subprocess.DEVNULL,
                )
                nodes = json.loads(out).get("data", {}).get("search", {}).get("nodes", [])
                parsed: list[dict[str, Any]] = []
                for n in nodes:
                    if not isinstance(n, dict) or not n.get("number"):
                        continue
                    created = str(n.get("createdAt") or "")
                    try:
                        ts = datetime.datetime.fromisoformat(created.replace("Z", "+00:00")).timestamp()
                    except ValueError:
                        continue
                    c_nodes = ((n.get("commits") or {}).get("nodes") or [])
                    author = ""
                    if c_nodes:
                        author = str((((c_nodes[0] or {}).get("commit") or {}).get("author") or {}).get("name") or "")
                    mach = "mini" if author == "Angel_Damian" else ("air" if author == "Miranda" else ("pod" if author == "Caliko06" else "mini"))
                    parsed.append({
                        "number": f"#{n['number']}",
                        "ts": ts,
                        "state": str(n.get("state") or ""),
                        "machine": mach,
                        "title": str(n.get("title") or ""),
                    })
                with self.lock:
                    self.gh_prs = parsed
                    self.gh_ok = True
                    if rivals:
                        self.rivals = rivals
            except Exception:
                with self.lock:
                    self.gh_ok = False
                    if rivals:
                        self.rivals = rivals
            self.stop_ev.wait(20.0)


# ---------- Core helpers preserved for tests & snapshot ----------
def render_stage_bar(phase: str, status: str) -> str:
    """Render a compact 5-stage Shipping bar: gen -> queue -> check -> submit -> pr."""
    idx = PHASE_INDEX.get(phase, 0)
    if status in ("verified", "submitted", "staged"):
        idx = 4
    done_fail = status in ("lean_fail", "lint_fail", "solver_fail", "submit_fail", "hypothesis_failed")
    segs: list[str] = []
    for i in range(5):
        if i < idx:
            segs.append("━━━")
        elif i == idx:
            if status in ("verified", "submitted", "staged"):
                segs.append("━━●")
            elif done_fail:
                segs.append("━━✗")
            else:
                segs.append("━━○")
        else:
            segs.append("───")
    return "".join(segs)


def _read_recent_events(events_path: Path, limit: int = 250) -> list[dict[str, Any]]:
    if not events_path.is_file():
        return []
    lines = events_path.read_text(encoding="utf-8", errors="ignore").splitlines()
    out: list[dict[str, Any]] = []
    for line in lines[-limit:]:
        try:
            out.append(json.loads(line))
        except json.JSONDecodeError:
            continue
    return out


def extract_active_units(
    events: list[dict[str, Any]],
    now: float | None = None,
    ttl_s: float = ACTIVE_TTL_SECS,
) -> list[dict[str, Any]]:
    now_ts = time.time() if now is None else now
    latest: dict[str, dict[str, Any]] = {}
    for ev in events:
        uid = str(ev.get("unit_id") or "")
        if not uid:
            continue
        latest[uid] = ev
    active: list[dict[str, Any]] = []
    for ev in latest.values():
        if str(ev.get("status", "")) in TERMINAL_STATUSES:
            continue
        epoch = float(ev.get("epoch") or 0.0)
        if epoch > 0 and (now_ts - epoch) > ttl_s:
            continue
        active.append(ev)
    active.sort(key=lambda e: float(e.get("epoch") or 0.0), reverse=True)
    return active


def extract_pipeline_rows(
    events: list[dict[str, Any]],
    now: float | None = None,
    active_ttl: float = ACTIVE_TTL_SECS,
    done_ttl: float = DONE_TTL_SECS,
) -> list[dict[str, Any]]:
    now_ts = time.time() if now is None else now
    latest: dict[str, dict[str, Any]] = {}
    first_seen: dict[str, float] = {}
    for ev in events:
        uid = str(ev.get("unit_id") or "")
        if not uid or uid.startswith("pid-"):
            continue
        ep = float(ev.get("epoch") or 0.0)
        if uid not in first_seen and ep > 0:
            first_seen[uid] = ep
        latest[uid] = ev

    rows: list[dict[str, Any]] = []
    for uid, ev in latest.items():
        st = str(ev.get("status", ""))
        ep = float(ev.get("epoch") or 0.0)
        age = (now_ts - ep) if ep > 0 else 0.0
        is_term = st in TERMINAL_STATUSES
        if is_term and age > done_ttl:
            continue
        if not is_term and ep > 0 and age > active_ttl:
            continue
        row = dict(ev)
        row["_is_active"] = not is_term
        row["_elapsed"] = float(ev.get("elapsed_s") or 0.0) if is_term else max(0.0, now_ts - first_seen.get(uid, now_ts))
        rows.append(row)

    rows.sort(key=lambda r: (0 if r["_is_active"] else 1, -float(r.get("epoch") or 0.0)))
    return rows


def _memory_telemetry() -> tuple[float, float]:
    try:
        if sys.platform == "darwin":
            tot_b = int(subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True, timeout=1).strip())
            vm = subprocess.check_output(["vm_stat"], text=True, timeout=1)
            page_sz = 16384
            m_pg = re.search(r"page size of (\d+) bytes", vm)
            if m_pg:
                page_sz = int(m_pg.group(1))
            def _pages(label: str) -> int:
                m = re.search(rf"{re.escape(label)}:\s+(\d+)\.", vm)
                return int(m.group(1)) if m else 0
            used_pages = max(0, _pages("Anonymous pages") - _pages("Pages purgeable")) + _pages("Pages wired down") + _pages("Pages occupied by compressor")
            return round((used_pages * page_sz) / (1024 ** 3), 1), round(tot_b / (1024 ** 3), 1)
    except Exception:
        pass
    return 0.0, 0.0


def _system_telemetry() -> dict[str, Any]:
    load1 = 0.0
    try:
        load1 = os.getloadavg()[0]
    except Exception:
        pass
    lean_procs = 0
    try:
        out = subprocess.check_output(["ps", "-eo", "comm="], text=True, timeout=2)
        lean_procs = sum(1 for ln in out.splitlines() if os.path.basename(ln.strip()) == "lean")
    except Exception:
        pass
    mem_used, mem_total = _memory_telemetry()
    return {
        "load1": round(load1, 2),
        "cpus": os.cpu_count() or 1,
        "lean_procs": lean_procs,
        "mem_used_gb": mem_used,
        "mem_total_gb": mem_total,
    }


def compute_gap_race(our_handle: str, prs: list[dict[str, Any]]) -> list[dict[str, Any]]:
    if not our_handle:
        return []
    by_unit: dict[str, list[tuple[str, float]]] = {}
    for pr in prs:
        title = str(pr.get("title") or "")
        author = str((pr.get("author") or {}).get("login") or pr.get("user") or "")
        created = str(pr.get("createdAt") or "")
        if not author or not created:
            continue
        try:
            ts = datetime.datetime.fromisoformat(created.replace("Z", "+00:00")).timestamp()
        except ValueError:
            continue
        for uid in re.findall(r"\bL-[a-zA-Z0-9_-]+\b", title):
            by_unit.setdefault(uid, []).append((author, ts))

    results: list[dict[str, Any]] = []
    hl = our_handle.lower()
    for uid, entries in by_unit.items():
        ours = [ts for a, ts in entries if a.lower() == hl]
        if not ours:
            continue
        our_ts = min(ours)
        rivals = [ts for a, ts in entries if a.lower() != hl]
        if not rivals:
            results.append({"unit_id": uid, "verdict": "ALONE", "delta_s": 0, "ts": our_ts})
        else:
            first_rival = min(rivals)
            delta = int(round(first_rival - our_ts))
            verdict = "LEAD" if delta >= 0 else "BEHIND"
            results.append({"unit_id": uid, "verdict": verdict, "delta_s": delta, "ts": our_ts})
    results.sort(key=lambda r: r["ts"], reverse=True)
    return results[:5]


def _throughput_last_hour(ledger: Ledger) -> tuple[int, int]:
    cutoff = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 3600))
    row_v = ledger._conn.execute(
        "SELECT COUNT(*) AS n FROM receipts WHERE status IN ('verified', 'submitted', 'staged') AND created_at >= ?",
        (cutoff,),
    ).fetchone()
    row_s = ledger._conn.execute(
        "SELECT COUNT(*) AS n FROM receipts WHERE status = 'submitted' AND created_at >= ?",
        (cutoff,),
    ).fetchone()
    return int(row_v["n"]), int(row_s["n"])


def _stage_timings_p50(ledger: Ledger) -> tuple[float, float, float]:
    """Return (gen_p50, check_p50, submit_p50) from recent receipts."""
    cutoff = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 3600))
    rows = ledger._conn.execute(
        "SELECT status, elapsed_s FROM receipts WHERE created_at >= ? ORDER BY id DESC LIMIT 120",
        (cutoff,),
    ).fetchall()
    gen_t = [float(r["elapsed_s"]) for r in rows if r["status"] in ("verified", "submitted", "staged") and float(r["elapsed_s"] or 0) > 0]
    chk_t = [float(r["elapsed_s"]) for r in rows if r["status"] in ("verified", "staged") and float(r["elapsed_s"] or 0) > 0]
    sub_t = [float(r["elapsed_s"]) for r in rows if r["status"] == "submitted" and float(r["elapsed_s"] or 0) > 0]
    def _p50(v: list[float], default: float) -> float:
        if not v:
            return default
        s = sorted(v)
        return s[len(s) // 2]
    return _p50(gen_t, 35.0), _p50(chk_t, 90.0), _p50(sub_t, 30.0)


def _count_staged(runs_dir: Path) -> int:
    sdir = runs_dir / "staged"
    if not sdir.is_dir():
        return 0
    return sum(1 for _ in sdir.glob("*/*/meta.json"))


def _read_pids(pids_path: Path) -> dict[str, Any]:
    if not pids_path.is_file():
        return {}
    try:
        return json.loads(pids_path.read_text(encoding="utf-8"))
    except Exception:
        return {}


_SQL_STATE_MAP: dict[str, tuple[str, str, bool]] = {
    "DISCOVERED": ("gen", "queued", True),
    "SOLVING": ("gen", "running", True),
    "QUEUED_LEAN": ("queue", "waiting", True),
    "VERIFYING": ("check", "checking", True),
    "QUEUED_SUBMIT": ("submit", "waiting", True),
    "SUBMITTING": ("submit", "submitting", True),
    "VERIFIED_PENDING_SUBMIT": ("submit", "submit_fail", False),
    "STAGED": ("pr", "staged", False),
    "VERIFIED": ("pr", "verified", False),
    "SUBMITTED": ("pr", "submitted", False),
    "PR_EXISTS": ("submit", "pr_exists", False),
    "FAILED_PERMANENT": ("check", "lean_fail", False),
}


def _k_from_path_or_detail(lean_path: str, detail: str) -> str:
    m = re.search(r"__k(\d+)", lean_path or "") or re.search(r"\bk=(\d+)", detail or "")
    return f"k{m.group(1)}" if m else ""


def _rows_from_ledger_units(unit_rows: list[dict[str, Any]], now_ts: float) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    active: list[dict[str, Any]] = []
    merged: list[dict[str, Any]] = []
    for u in unit_rows:
        st_key = str(u.get("state") or "")
        phase, status, is_act = _SQL_STATE_MAP.get(st_key, ("gen", st_key.lower(), False))
        started = float(u.get("started_at") or u.get("updated_at") or now_ts)
        updated = float(u.get("updated_at") or now_ts)
        row = {
            "unit_id": str(u.get("unit_id") or ""),
            "solver": str(u.get("solver") or ""),
            "k": _k_from_path_or_detail(str(u.get("lean_path") or ""), str(u.get("detail") or "")),
            "phase": phase,
            "status": status,
            "worker": str(u.get("worker") or ""),
            "detail": str(u.get("detail") or ""),
            "epoch": updated,
            "_is_active": is_act,
            "_elapsed": max(0.0, (now_ts - started) if is_act else (updated - started)),
        }
        merged.append(row)
        if is_act:
            active.append(row)
    return active, merged


def collect_snapshot(cfg: Config, mon: _LiveMonitors | None = None) -> dict[str, Any]:
    reg = SolverRegistry(cfg.root / "solvers", auto_waves_path=cfg.runs_dir / "auto_waves.json")
    ledger = Ledger(cfg.ledger_path)
    try:
        summary = ledger.summary()
        v_hr, s_hr = _throughput_last_hour(ledger)
        gen_p50, chk_p50, sub_p50 = _stage_timings_p50(ledger)
        recent_receipts = ledger.recent(8)
        sql_units = ledger.recent_units(done_window_s=DONE_TTL_SECS, limit=30)
        zerodays = len(ledger.list_waves("ZERODAY"))
        nodes = ledger.list_nodes()
    finally:
        ledger.close()
    raw_events = _read_recent_events(cfg.runs_dir / "events.jsonl", limit=250)
    if sql_units:
        active_units, pipeline_rows = _rows_from_ledger_units(sql_units, time.time())
    else:
        active_units = extract_active_units(raw_events)
        pipeline_rows = extract_pipeline_rows(raw_events)
    events = list(reversed(raw_events))[:60]
    pids = _read_pids(cfg.runs_dir / "pids.json")
    sup_up = is_supervisor_running(cfg)
    stealth = is_stealth(cfg)
    runtime = read_runtime_status(cfg)
    n_solv = sum(1 for r in active_units if r.get("phase") in ("gen", "solve"))
    n_lean = sum(1 for r in active_units if r.get("phase") in ("check", "lean"))
    n_subm = sum(1 for r in active_units if r.get("phase") == "submit")
    v_state, v_reason = compute_verbatim_status(
        supervisor_up=sup_up,
        sleeping=stealth,
        runtime=runtime,
        active_solving=n_solv,
        active_lean=n_lean,
        active_submit=n_subm,
    )

    mini_h: HostTelemetry | None = None
    air_h: HostTelemetry | None = None
    air_label = ""
    desk_issuing = "open"
    desk_offerable = int(runtime.get("board_open") or 0)
    gh_prs: list[dict[str, Any]] = []
    gh_ok = False
    rivals: dict[str, float] = {}

    if mon is not None:
        with mon.lock:
            mini_h = dataclasses.replace(mon.mini, procs=list(mon.mini.procs), hist=collections.deque(mon.mini.hist, maxlen=120))
            air_h = dataclasses.replace(mon.air, procs=list(mon.air.procs), hist=collections.deque(mon.air.hist, maxlen=120)) if mon.air_target else None
            air_label = mon.air_label
            desk_issuing = mon.desk_issuing
            desk_offerable = mon.desk_offerable
            gh_prs = list(mon.gh_prs)
            gh_ok = mon.gh_ok
            rivals = dict(mon.rivals)

    return {
        "time": time.strftime("%H:%M:%S"),
        "solvers": len(reg.solvers),
        "auto_routes": len(reg.auto_routes),
        "supervisor_up": sup_up,
        "stealth": stealth,
        "wave_notify": is_wave_notify_enabled(cfg),
        "last_wave_alert": read_last_wave_alert(cfg),
        "runtime": runtime,
        "verbatim_state": v_state,
        "verbatim_reason": v_reason,
        "sys": _system_telemetry(),
        "verified_hr": v_hr,
        "submitted_hr": s_hr,
        "staged_count": _count_staged(cfg.runs_dir),
        "timings_p50": (gen_p50, chk_p50, sub_p50),
        "summary": summary,
        "active": active_units,
        "pipeline_rows": pipeline_rows,
        "events": events,
        "recent_receipts": recent_receipts,
        "pids": pids,
        "zerodays": zerodays,
        "nodes": nodes,
        "mini_host": mini_h,
        "air_host": air_h,
        "air_label": air_label,
        "desk_issuing": desk_issuing,
        "desk_offerable": desk_offerable,
        "gh_prs": gh_prs,
        "gh_ok": gh_ok,
        "rivals": rivals,
    }


def render_snapshot_text(cfg: Config) -> str:
    """Plain-text Shipping snapshot renderer (for non-TTY terminals and automated tests)."""
    snap = collect_snapshot(cfg)
    s = snap["summary"]
    by_st = s["by_status"]
    sys_info = snap["sys"]
    daemons = " ".join(
        f"{k}:{'UP' if v.get('pid') else 'DOWN'}" for k, v in snap["pids"].items()
    ) or "manual"
    fleet_str = " ".join(
        f"{n['name']}:{'UP' if n.get('healthy') else 'COOL'}" for n in snap.get("nodes", [])
    ) or "local"
    lines = [
        (
            f"ZAMA SHIPPING [{snap['time']}] [{snap['verbatim_state']}]  solvers={snap['solvers']}+{snap['auto_routes']}  "
            f"active={len(snap['active'])}  staged={snap.get('staged_count', 0)}  uncovered={snap.get('zerodays', 0)}  "
            f"verified/h={snap['verified_hr']}  submitted/h={snap['submitted_hr']}  "
            f"alerts={'ON' if snap.get('wave_notify') else 'OFF'}"
        ),
        f"STATUS: {snap['verbatim_reason']}",
        (
            f"HOST load={sys_info['load1']}/{sys_info['cpus']}cpu  "
            f"mem={sys_info.get('mem_used_gb', 0)}/{sys_info.get('mem_total_gb', 0)}G  "
            f"lean={sys_info['lean_procs']}  fleet=[{fleet_str}]  daemons=[{daemons}]"
        ),
        "-" * 92,
        (
            f"VERIFIED: {by_st.get('verified', 0):<5d} "
            f"SUBMITTED: {by_st.get('submitted', 0):<5d} "
            f"STAGED: {snap.get('staged_count', 0):<5d} "
            f"LEAN_FAIL: {by_st.get('lean_fail', 0):<5d} "
            f"SOLVER_FAIL: {by_st.get('solver_fail', 0):<5d}"
        ),
        "-" * 92,
        f"{'UNIT':16s} {'SOLVER':10s} {'gen  que  chk  sub  pr':18s} {'STATUS':12s} {'ELAPSED':>7s}  {'NODE/DETAIL'}",
    ]
    if snap["pipeline_rows"]:
        for r in snap["pipeline_rows"][:12]:
            bar = render_stage_bar(str(r.get("phase", "")), str(r.get("status", "")))
            lines.append(
                f"{str(r.get('unit_id','')):16s} {str(r.get('solver','')):10s} {bar:18s} "
                f"{str(r.get('status','')):12s} {r.get('_elapsed', 0.0):6.1f}s  "
                f"{str(r.get('worker',''))} {str(r.get('detail',''))[:32]}"
            )
    else:
        lines.append("  (no active units — run `./zama ship` or `./zama race` to start)")
    return "\n".join(lines)


# ---------- Exact Shipping ANSI helpers ----------
def _vis_len(s: str) -> int:
    return len(_ANSI_RE.sub("", s))


def _pad(s: str, width: int) -> str:
    f = _fit(s, width)
    vl = _vis_len(f)
    return f + (" " * max(0, width - vl))


def _fit(s: str, width: int) -> str:
    if width <= 0:
        return ""
    out: list[str] = []
    vis = 0
    i = 0
    n = len(s)
    while i < n and vis < width:
        if s[i] == "\x1b":
            m = _ANSI_RE.match(s, i)
            if m:
                out.append(m.group(0))
                i = m.end()
                continue
        out.append(s[i])
        vis += 1
        i += 1
    if "\x1b[" in "".join(out):
        out.append(RST)
    return "".join(out)


def _heat(f: float) -> str:
    if f > 0.9:
        return R
    if f > 0.7:
        return AM
    return W


def _bar(f: float, w: int) -> str:
    cl = max(0.0, min(1.0, f))
    n = int(round(w * cl))
    return f"{_heat(cl)}{'█' * n}{D}{'░' * (w - n)}{RST}"


def _spark(hist: collections.deque[float] | list[float], vmax: float, w: int) -> str:
    take = list(hist)[-w:]
    s = " " * max(0, w - len(take))
    for x in take:
        f = max(0.0, min(1.0, x / max(1.0, vmax)))
        s += _heat(f) + _SPARK_B[int(round(f * 7.0))]
    return s + RST


def _bins_spark(vals: list[float]) -> str:
    mx = max([1.0] + vals)
    parts: list[str] = []
    for x in vals:
        if x <= 0.0:
            parts.append(f"{D}▁")
        else:
            parts.append(f"{OK}{_BINS_B[int(round((x / mx) * 6.0))]}")
    return "".join(parts) + RST


def _rule(title: str, cmd: str, width: int) -> str:
    head = f"{D}──{RST} {R}{title}{G}:~#{RST} {W}{cmd}{RST} "
    rem = max(2, width - _vis_len(head))
    return f"{head}{D}{'─' * rem}{RST}"


def _dur(secs: float) -> str:
    s = max(0, int(secs))
    if s < 60:
        return f"{s}s"
    if s < 3600:
        return f"{s // 60}m{s % 60:02d}s"
    return f"{s // 3600}h{(s % 3600) // 60:02d}m"


def _decrypt(s: str, p: float, seed: int) -> str:
    n = len(s)
    cut = int(n * p)
    out = []
    for i, ch in enumerate(s):
        if i < cut or ch == " ":
            out.append(ch)
        else:
            out.append(_GLITCH[(seed * 31 + i * 7919) % len(_GLITCH)])
    return "".join(out)


def _gb(b: int) -> float:
    return b / 1073741824.0


def _host_panel(name: str, h: HostTelemetry | None, w: int, fallback_sys: dict[str, Any] | None = None) -> list[str]:
    """Render Shipping's exact `top` host panel (CPU sparkline, Activity Monitor RAM+compr+swap, top procs)."""
    if h is None or h.at == 0.0:
        if fallback_sys is not None:
            # Non-TTY / unit-test fallback without background thread
            load1 = float(fallback_sys.get("load1") or 0.0)
            cpus = int(fallback_sys.get("cpus") or 1)
            mu = float(fallback_sys.get("mem_used_gb") or 0.0)
            mt = float(fallback_sys.get("mem_total_gb") or 16.0)
            sw = max(8, min(36, w - 26))
            return [
                f" {W}{BLD}{name:<5}{RST}{OK}●{RST} {G}live{RST}   {G}load{RST} {W}{load1:.2f}{RST}  {G}{cpus} cores{RST}",
                f" {G}mem  {RST}{_bar(mu / max(1.0, mt), sw)} {W}{BLD}{mu:.1f}{RST}{G}/{mt:.0f}G{RST}  {G}lean{RST} {W}{fallback_sys.get('lean_procs', 0)}{RST}",
            ]
        return [f" {W}{BLD}{name:<5}{RST} {G}connecting…{RST}"]

    stale = int(time.monotonic() - h.at)
    if not h.ok:
        state = f"{RB}● offline{RST}"
    elif stale > 8:
        state = f"{AM}● {stale}s stale{RST}"
    else:
        state = f"{OK}●{RST} {G}live{RST}"

    memf = (h.used / h.mem) if h.mem > 0 else 0.0
    mem_sfx = f" {W}{BLD}{_gb(h.used):.1f}{RST}{G}/{_gb(h.mem):.0f}G{RST}"
    extra = f"{G}compr {_gb(h.compr):.1f}  swap {h.swap_mb / 1024.0:.1f}G{RST}"
    wide = w >= 88
    sw = max(8, min(58, w - 7 - _vis_len(mem_sfx) - ((2 + _vis_len(extra)) if wide else 0)))

    lines = [
        f" {W}{BLD}{name:<5}{RST}{state}   {G}load{RST} {W}{h.load}{RST}  {G}{int(h.ncpu)} cores{RST}"
        + ("" if wide else f"  {extra}"),
        f" {G}cpu  {RST}{_spark(h.hist, 100.0, sw)} {W}{BLD}{h.cpu:>3.0f}%{RST}",
        f" {G}mem  {RST}{_bar(memf, sw)}{mem_sfx}" + (f"  {extra}" if wide else ""),
    ]
    grp: dict[str, list[float]] = {}
    for p in h.procs:
        pn = _proc_name(p.cmd)
        e = grp.setdefault(pn, [0, 0, 0.0])
        e[0] += 1
        e[1] += p.rss_kb
        e[2] += p.cpu
    ranked = sorted(grp.items(), key=lambda kv: kv[1][2] + kv[1][1] / 1e5, reverse=True)[:5]
    parts = [
        f"{W}{pn}{G}{f'×{int(c)}' if c > 1 else ''}{RST} {r / 1048576.0:.1f}G {G}{cpu:.0f}%{RST}"
        for pn, (c, r, cpu) in ranked
    ]
    lines.append(f" {G}top  {RST}" + f"{D} │ {RST}".join(parts))
    return lines


def _ansi_track(phase: str, status: str, elapsed: float, expect: float, is_active: bool, frame: int) -> str:
    sw = 7
    idx = PHASE_INDEX.get(phase, 0)
    if status in ("verified", "submitted", "staged"):
        idx = 4
    done_ok = status in ("verified", "submitted")
    done_staged = status == "staged"
    done_fail = status in ("lean_fail", "lint_fail", "solver_fail", "submit_fail", "hypothesis_failed", "pr_exists")
    segs: list[str] = []
    for i in range(5):
        if done_ok:
            segs.append(f"{OK}{'━' * sw}")
        elif done_staged:
            segs.append(f"{PC}{'━' * sw}" if i < 4 else f"{PC}━━●{D}{'┄' * (sw - 3)}")
        elif done_fail:
            if i < idx:
                segs.append(f"{G}{'━' * sw}")
            elif i == idx:
                segs.append(f"{G}━━{RB}✗{D}{'┄' * (sw - 3)}")
            else:
                segs.append(f"{D}{'┄' * sw}")
        elif i < idx:
            segs.append(f"{G}{'━' * sw}")
        elif i == idx:
            frac = min(0.92, max(0.08, elapsed / max(1.0, expect))) if is_active else 0.5
            n = int(round((sw - 1) * frac))
            head = (f"{RB}●" if frame % 6 < 3 else f"{R}●") if is_active else f"{G}○"
            segs.append(f"{W}{'━' * n}{head}{D}{'┄' * (sw - 1 - n)}")
        else:
            segs.append(f"{D}{'┄' * sw}")
    return "".join(segs) + RST


def _render_ansi_frame(
    cfg: Config,
    snap: dict[str, Any],
    *,
    width: int,
    height: int,
    frame: int,
    show_noise: bool,
    flash_msg: str,
    calm: bool = False,
) -> list[str]:
    by_st = snap["summary"]["by_status"]
    sys_info = snap["sys"]
    sup_up = bool(snap.get("supervisor_up", is_supervisor_running(cfg)))
    v_state = str(snap.get("verbatim_state", "IDLE"))
    v_reason = str(snap.get("verbatim_reason", ""))
    wave_notify = bool(snap.get("wave_notify", True))
    now_ts = time.time()

    mini_h: HostTelemetry | None = snap.get("mini_host")
    air_h: HostTelemetry | None = snap.get("air_host")
    gh_prs: list[dict[str, Any]] = snap.get("gh_prs") or []
    gh_ok = bool(snap.get("gh_ok"))
    rivals: dict[str, float] = snap.get("rivals") or {}
    gen_exp, chk_exp, sub_exp = snap.get("timings_p50") or (35.0, 90.0, 30.0)
    staged_n = int(snap.get("staged_count") or 0)

    # ---- Header line 1 (exact Shipping style) ----
    if v_state == "WORKING":
        state_s = f"{OK}{BLD}● AWAKE{RST}"
    elif v_state == "SLEEPING":
        state_s = f"{AM}{BLD}◐ ASLEEP{RST}"
    elif v_state == "OFFLINE":
        state_s = f"{RB}{BLD}■ OFFLINE{RST}"
    elif v_state in ("DESK_ERROR", "STALLED"):
        state_s = f"{R}{BLD}▲ {v_state}{RST}"
    else:
        state_s = f"{OK}{BLD}● AWAKE{RST}"

    iss = str(snap.get("desk_issuing") or "open")
    off = int(snap.get("desk_offerable") or 0)
    if iss == "paused":
        desk_s = f"{AM}{BLD}DESK PAUSED{RST} {G}{off} old offerable{RST}"
    elif iss == "unreachable":
        desk_s = f"{R}{BLD}DESK UNREACHABLE{RST}"
    elif iss == "checking":
        desk_s = f"{D}desk: checking…{RST}"
    else:
        desk_s = f"{OK}{BLD}DESK OPEN{RST} {G}{off} offerable{RST}"

    sup_s = f"{OK}●{RST} {G}zama{RST}" if sup_up else f"{RB}○ down{RST}"
    daemons = [f"{G if v.get('pid') else R}{k}{RST}" for k, v in snap.get("pids", {}).items()]
    daemons_s = f"{D}·{RST}".join(daemons)
    left1 = (
        f" {RB}▍{RST}{W}{BLD}zama{RST}  {G}pequalnp race{RST}   {state_s}  {desk_s}   "
        f"{sup_s}  {daemons_s}   {G}solvers{RST} {W}{snap['solvers']}{D}+{PC}{snap['auto_routes']}{RST}"
    )
    right1 = f"{W}{BLD}{snap['time']}{RST} "
    out: list[str] = [f"{_pad(left1, max(1, width - _vis_len(right1)))}{right1}"]

    # ---- Header line 2 (counts, PRs/60m, PRs/10m, mini/air split, staged, bottleneck, last PR) ----
    rows = list(snap["pipeline_rows"])
    if not show_noise:
        rows = [r for r in rows if r.get("status") not in ("solver_fail", "lint_fail")]
    n_gen = sum(1 for r in snap["active"] if r.get("phase") in ("gen", "solve"))
    n_que = sum(1 for r in snap["active"] if r.get("phase") == "queue")
    n_chk = sum(1 for r in snap["active"] if r.get("phase") in ("check", "lean"))
    n_sub = sum(1 for r in snap["active"] if r.get("phase") == "submit")

    def _prs_in(secs: float, mach: str = "") -> int:
        return sum(1 for p in gh_prs if (now_ts - p["ts"]) <= secs and (not mach or p["machine"] == mach))

    pr60 = _prs_in(3600) if gh_prs else int(snap["submitted_hr"])
    pr10 = _prs_in(600)
    pr_mini = _prs_in(3600, "mini")
    pr_air = _prs_in(3600, "air")

    # Bottleneck calculation (exact Shipping logic)
    worst: tuple[str, float] | None = None
    for r in snap["active"]:
        ph = str(r.get("phase") or "gen")
        ex = gen_exp if ph in ("gen", "solve") else (chk_exp if ph in ("check", "lean") else (sub_exp if ph == "submit" else 0.0))
        if ex > 0:
            q = float(r.get("_elapsed") or 0.0) / ex
            if worst is None or q > worst[1]:
                worst = (ph, q)
    if worst:
        bn = f"{RB if worst[1] > 2.0 else W}{BLD}{worst[0]}{RST} {G}({worst[1]:.1f}x typical){RST}"
    else:
        bn = f"{G}none{RST}"

    if gh_prs:
        lp = gh_prs[0]
        last_s = f"{G}last PR{RST} {OK}{lp['number']}{RST} {G}on {lp['machine']}{RST} {W}{_dur(now_ts - lp['ts'])}{RST} {G}ago{RST}"
    else:
        last_s = f"{G}no PR yet{RST}"

    staged_s = f"  {G}staged{RST} {PC}{BLD}{staged_n}{RST}" if staged_n > 0 else f"  {G}staged{RST} {D}0{RST}"
    now_s = (
        f" {R}>{RST} {W}{BLD}{n_chk}{RST} {G}compiling{RST}  "
        f"{W}{BLD}{n_gen}{RST} {G}generating{RST}  "
        f"{W}{BLD}{n_que}{RST} {G}queued{RST}  "
        f"{W}{BLD}{n_sub}{RST} {G}submitting{RST}   "
        f"{G}PRs{RST} {OK}{BLD}{pr60}{RST}{G}/60m{RST} {D}·{RST} {OK}{BLD}{pr10}{RST}{G}/10m{RST}  "
        f"{G}mini{RST} {W}{BLD}{pr_mini}{RST} {D}·{RST} {G}air{RST} {W}{BLD}{pr_air}{RST}"
        f"{staged_s}  {G}bottleneck{RST} {bn}"
    )
    out.append(f"{_pad(now_s, max(1, width - _vis_len(last_s) - 1))}{last_s} ")

    # Line 3: verbatim status + wave alert
    v_col = OK if v_state == "WORKING" else (AM if v_state in ("SLEEPING", "STARTING") else (R if v_state in ("OFFLINE", "DESK_ERROR", "STALLED") else G))
    wave_alert = snap.get("last_wave_alert") or {}
    wave_badge = ""
    if wave_alert and (now_ts - float(wave_alert.get("ts") or 0.0)) < 1800:
        wave_badge = f"   {PC}{BLD}[NEW WAVE {wave_alert.get('kind', '')} · {wave_alert.get('count', 0)}u]{RST}"
    out.append(f" {G}status{RST} {v_col}{v_reason}{RST}{wave_badge}")
    out.append("")

    # ---- Responsive 2-column (wide >= 150) or stacked layout ----
    two = width >= 150
    sw = max(54, min(78, width - 108)) if two else width
    mw = (width - sw - 2) if two else width
    body_h = max(6, height - len(out) - 1)

    # ---- Side column: Mini top + Air top + Scoreboard + Gap Race ----
    side: list[str] = []
    if two:
        side.append(_rule("root@mini", "top", sw))
        side.extend(_host_panel("mini", mini_h, sw, fallback_sys=sys_info))
        if air_h is not None or snap.get("air_label"):
            side.append(_rule("root@air", "top", sw))
            side.extend(_host_panel("air", air_h, sw))
    else:
        side.append(_rule("root@mini", "top", sw))
        side.extend(_host_panel("mini", mini_h, sw, fallback_sys=sys_info))
        if air_h is not None or snap.get("air_label"):
            side.append(_rule("root@air", "top", sw))
            side.extend(_host_panel("air", air_h, sw))

    # Scoreboard (5-min bins sparkline + timing + funnel)
    buckets = [0.0] * 12
    for p in gh_prs:
        b = int((now_ts - p["ts"]) // 300)
        if 0 <= b < 12:
            buckets[11 - b] += 1.0
    pr_spark = _bins_spark(buckets)
    lost = int(by_st.get("pr_exists", 0))
    failed = int(by_st.get("lean_fail", 0)) + int(by_st.get("submit_fail", 0))
    genfail = int(by_st.get("solver_fail", 0))
    zd = int(snap.get("zerodays", 0))
    zd_s = f"{PC}{BLD}{zd}{RST}" if zd else f"{G}0{RST}"
    side.append(_rule("root@mini", "./scoreboard --last 60m", sw))
    side.append(
        f" {G}shipped{RST} {OK}{BLD}{pr60}{RST} {G}PRs{RST}  {pr_spark}  "
        f"{W}{pr10}{RST} {G}in 10m · pace{RST} {W}{pr10 * 6}/h{RST}"
    )
    side.append(
        f" {G}find{RST} {W}{_dur(gen_exp)}{RST} {D}→{RST} {G}check{RST} {W}{_dur(chk_exp)}{RST} "
        f"{D}→{RST} {G}submit{RST} {W}{_dur(sub_exp)}{RST} {D}│{RST} {G}staged{RST} {PC}{BLD}{staged_n}{RST}"
    )
    side.append(
        f" {G}total{RST} {W}{snap['summary']['total']}{RST} {D}·{RST} "
        f"{G}ver{RST} {W}{by_st.get('verified', 0)}{RST} {D}·{RST} "
        f"{G}fail{RST} {R}{failed}{RST} {D}·{RST} "
        f"{D}no-proof {genfail}{RST} {D}·{RST} {G}zd{RST} {zd_s}"
    )

    # Gap Race (exact Shipping `./gaprace --last 60m`)
    side.append(_rule("root@mini", "./gaprace --last 60m", sw))
    mine: dict[str, tuple[float, str, str]] = {}
    for p in gh_prs:
        m_u = re.search(r"\bL-[a-zA-Z0-9_-]+\b", p["title"])
        if not m_u:
            continue
        u = m_u.group(0)
        if (now_ts - p["ts"]) > 3600:
            continue
        if u not in mine or p["ts"] < mine[u][0]:
            mine[u] = (p["ts"], p["number"], p["state"])
    races: list[tuple[float, str, float | None, str, str]] = []
    for u, (our_t, num, st_s) in mine.items():
        gap = (rivals[u] - our_t) if u in rivals else None
        races.append((our_t, u, gap, num, st_s))
    races.sort(key=lambda r: r[0], reverse=True)
    ahead = [r[2] for r in races if r[2] is not None and r[2] >= 0]
    behind = [r[2] for r in races if r[2] is not None and r[2] < 0]
    alone = sum(1 for r in races if r[2] is None)
    dec = len(ahead) + len(behind)
    win_s = f"{100.0 * len(ahead) / dec:.0f}%" if dec > 0 else "-"
    side.append(
        f" {G}gap race{RST}  {OK}{BLD}{len(ahead)}{RST} {G}first{RST} {D}·{RST} "
        f"{RB if behind else W}{BLD}{len(behind)}{RST} {G}behind{RST} {D}·{RST} "
        f"{W}{alone}{RST} {G}alone{RST}  {G}win{RST} {W}{win_s}{RST}"
    )
    if races:
        strip = "".join(
            (f"{OK}▲" if (r[2] is not None and r[2] >= 0) else (f"{RB}▼" if r[2] is not None else f"{W}◇"))
            for r in reversed(races[:30])
        )
        side.append(f" {strip}{RST} {D}→ now{RST}")
        r0 = races[0]
        hms = time.strftime("%H:%M:%S", time.localtime(r0[0]))
        if r0[2] is not None and r0[2] >= 0:
            gl, col, what = "▲", OK, f"{_dur(r0[2])} ahead"
        elif r0[2] is not None:
            gl, col, what = "▼", RB, f"{_dur(abs(r0[2]))} behind"
        else:
            gl, col, what = "◇", W, f"{_dur(now_ts - r0[0])} and counting"
        side.append(f" {D}{hms}{RST} {W}{r0[1]:<14}{RST} {col}{BLD}{gl}{RST} {col}{what:<16}{RST} {D}{r0[3]} {r0[4]}{RST}")
    else:
        side.append(f" {G}no PR of ours in the last 60m{RST}")

    if two and len(side) + 3 <= body_h:
        spaced: list[str] = []
        for idx_s, ln in enumerate(side):
            if idx_s > 0 and ln.startswith(f"{D}──"):
                spaced.append("")
            spaced.append(ln)
        side = spaced

    # ---- Main column: Pipeline board + Human event log ----
    rss_map = _proc_rss_by_unit([h for h in (mini_h, air_h) if h is not None])
    main_h = body_h if two else max(8, body_h - min(len(side), max(8, body_h // 2)))
    mainb: list[str] = []
    stage_hdr = "".join(f"{s:<7}" for s in STAGES)
    mainb.append(_rule("root@mini", "watch -n1 pipeline", mw))
    mainb.append(
        f"   {D}{'unit':<14} {'solver':<9} {'k':<4} {stage_hdr}  "
        f"{'doing':<10} {'elapsed':>7} {'typical':>7}  {'slot':<8} {'ram':>5}  detail{RST}"
    )

    room = max(4, main_h - 4)
    log_min = min(6, max(3, room // 3))
    pipe_room = max(3, room - log_min)
    shown = min(len(rows), max(1, pipe_room - 1))
    verb_map = {
        "running": "searching",
        "queued": "waiting",
        "waiting": "waiting",
        "checking": "compiling",
        "submitting": "opening PR",
        "staged": "staged",
        "submitted": "PR opened",
        "verified": "verified",
    }
    for r in rows[:shown]:
        st = str(r.get("status", ""))
        ph = str(r.get("phase", ""))
        is_act = bool(r.get("_is_active"))
        el = float(r.get("_elapsed", 0.0))
        exp = gen_exp if ph in ("gen", "solve") else (chk_exp if ph in ("check", "lean") else (sub_exp if ph == "submit" else 0.0))
        if is_act:
            lead = f"{RB}{SPIN[frame % len(SPIN)]}{RST}"
            uc = W
        elif st in ("verified", "submitted"):
            lead = f"{OK}✓{RST}"
            uc = G
        elif st == "staged":
            lead = f"{PC}◆{RST}"
            uc = PC
        elif st in ("lean_fail", "lint_fail", "solver_fail", "submit_fail", "hypothesis_failed"):
            lead = f"{R}✗{RST}"
            uc = G
        else:
            lead = f"{G}·{RST}"
            uc = G
        track = _ansi_track(ph, st, el, exp, is_act, frame)
        verb = verb_map.get(st, st)[:10]
        st_col = OK if st in ("verified", "submitted") else (PC if st == "staged" else (R if "fail" in st else (W if is_act else G)))
        el_col = RB if (is_act and exp > 0 and el > 2.0 * exp) else W
        typ_s = f"~{_dur(exp)}" if exp > 0 else "-"
        uid = str(r.get("unit_id", ""))
        rss_mb, _ = rss_map.get(uid, (0, 0))
        ram_s = f"{rss_mb / 1024.0:.1f}G" if rss_mb >= 100 else ""
        slot_s = str(r.get("worker", ""))[:8]
        raw_det = " ".join(str(r.get("detail", "")).split())
        mainb.append(
            f" {lead} {uc}{uid:<14}{RST} {G}{str(r.get('solver', '')):<9}{RST} {G}{str(r.get('k', '')):<4}{RST} "
            f"{track}  {st_col}{verb:<10}{RST} {el_col}{BLD}{_dur(el):>7}{RST} {D}{typ_s:>7}{RST}  "
            f"{W}{slot_s:<8}{RST} {G}{ram_s:>5}{RST}  {G}{raw_det}{RST}"
        )
    if not rows:
        mainb.append(f"   {G}nothing in flight — waiting for matching board units{RST}")
    elif len(rows) > shown:
        mainb.append(f"   {D}+{len(rows) - shown} more units{RST}")
    mainb.append("")

    # ---- Human Event Log (with dedup ×N & decrypt animation) ----
    mainb.append(_rule("root@mini", "tail -f zama air github" + (" --all" if show_noise else ""), mw))
    log_room = max(0, main_h - len(mainb))
    evs = [
        e for e in reversed(snap.get("events", []))
        if show_noise or e.get("status") not in ("solver_fail", "lint_fail")
    ]
    collapsed: list[dict[str, Any]] = []
    for e in evs:
        st = str(e.get("status", ""))
        det = " ".join(str(e.get("detail", "")).split())
        wk = str(e.get("worker", ""))
        if collapsed and collapsed[-1]["status"] == st and collapsed[-1]["detail"] == det and collapsed[-1]["worker"] == wk:
            collapsed[-1]["n"] += 1
            collapsed[-1]["ts"] = str(e.get("ts", ""))
            collapsed[-1]["unit_id"] = str(e.get("unit_id", ""))
            collapsed[-1]["epoch"] = float(e.get("epoch") or 0.0)
        else:
            collapsed.append({
                "ts": str(e.get("ts", "")),
                "worker": wk,
                "unit_id": str(e.get("unit_id", "")),
                "status": st,
                "detail": det,
                "epoch": float(e.get("epoch") or 0.0),
                "n": 1,
            })

    for idx_e, e in enumerate(collapsed[-log_room:]):
        st = e["status"]
        col = OK if st in ("verified", "submitted", "registered") else (PC if st == "staged" else (R if "fail" in st or st == "killed" else (AM if st == "restarting" else G)))
        gl = "✓" if st in ("verified", "submitted") else ("◆" if st == "staged" else ("✗" if "fail" in st else "›"))
        msg_raw = f"{st:<11} {e['detail']}".strip()
        age_ms = (now_ts - e["epoch"]) * 1000.0 if e["epoch"] > 0 else 9999.0
        if not calm and 0.0 <= age_ms < 260.0:
            msg_s = f"{RB}{_decrypt(msg_raw, age_ms / 260.0, idx_e + frame)}{RST}"
        else:
            msg_s = f"{col}{st:<11}{RST} {G}{e['detail']}{RST}"
        src_col = AM if "air" in e["worker"] or e["worker"].startswith(("s5", "s6", "s7", "s8", "s9")) else D
        rep_s = f" {D}×{e['n']}{RST}" if e["n"] > 1 else ""
        mainb.append(
            f" {D}{e['ts']:<8}{RST} {src_col}{e['worker']:<6}{RST} "
            f"{col}{gl}{RST} {W}{e['unit_id']:<14}{RST} {msg_s}{rep_s}"
        )

    if two:
        for i in range(body_h):
            left_l = _fit(mainb[i], mw) if i < len(mainb) else ""
            right_l = _fit(side[i], sw) if i < len(side) else ""
            out.append(f"{_pad(left_l, mw)}  {right_l}")
    else:
        out.extend(mainb[:main_h])
        out.extend(side)

    while len(out) < height - 1:
        out.append("")
    out = out[: max(1, height - 1)]

    if flash_msg:
        footer = f" {OK}{flash_msg}{RST}"
    else:
        footer = (
            f"{D} q quit · s sleep/wake · a start · k stop all · n wave alerts "
            f"· v {'hide' if show_noise else 'show'} noise · c {'enable' if calm else 'disable'} effects · e export "
            f"· mini 1s, air 2s ssh, gh 20s{RST}"
        )
    out.append(footer)
    return [_fit(line, width) + "\x1b[K" for line in out]


def run_tui(cfg: Config, refresh_s: float = 1.0, once: bool = False) -> int:
    """Shipping 1:1 parity raw ANSI 256-color diff TUI with background Mini/Air/GH probes."""
    mon = _LiveMonitors(cfg)
    mon.start()
    if once:
        time.sleep(2.2)
        snap = collect_snapshot(cfg, mon=mon)
        ts = shutil.get_terminal_size((170, 44))
        lines = _render_ansi_frame(
            cfg, snap, width=ts.columns, height=ts.lines, frame=0, show_noise=False, flash_msg="", calm=True
        )
        sys.stdout.write("\n".join(lines) + "\n")
        sys.stdout.flush()
        mon.stop()
        return 0

    fd = sys.stdin.fileno()
    old_attrs = termios.tcgetattr(fd)
    out = sys.stdout
    prev_lines: list[str] = []
    prev_size = (0, 0)
    frame = 0
    show_noise = False
    calm = bool(os.environ.get("ZAMA_CALM"))
    flash_msg = ""
    flash_until = 0.0
    last_snap_t = 0.0
    snap = collect_snapshot(cfg, mon=mon)
    last_seen_wave_ts = float((snap.get("last_wave_alert") or {}).get("ts") or 0.0)

    try:
        tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[2J")
        out.flush()
        while True:
            now = time.monotonic()
            if now - last_snap_t >= max(0.25, refresh_s):
                snap = collect_snapshot(cfg, mon=mon)
                last_snap_t = now
                wa = snap.get("last_wave_alert") or {}
                wa_ts = float(wa.get("ts") or 0.0)
                if wa_ts > last_seen_wave_ts:
                    last_seen_wave_ts = wa_ts
                    if snap.get("wave_notify", True):
                        out.write("\a")
                        flash_msg = f"NEW WAVE ({wa.get('kind', '')}): {wa.get('count', 0)} units — {str(wa.get('sample_title', ''))[:60]}"
                        flash_until = now + 8.0
            if flash_msg and now > flash_until:
                flash_msg = ""

            ts = shutil.get_terminal_size((160, 44))
            w, h = ts.columns, ts.lines
            if (w, h) != prev_size:
                out.write("\x1b[2J")
                prev_lines = []
                prev_size = (w, h)

            lines = _render_ansi_frame(
                cfg, snap, width=w, height=h, frame=frame, show_noise=show_noise, flash_msg=flash_msg, calm=calm
            )
            buf: list[str] = []
            for idx, line in enumerate(lines):
                if idx >= len(prev_lines) or prev_lines[idx] != line:
                    buf.append(f"\x1b[{idx + 1};1H{line}")
            if buf:
                out.write("".join(buf))
                out.flush()
            prev_lines = lines
            frame += 1

            tick = 0.09 if (snap["active"] and not calm) else 0.25
            rlist, _, _ = select.select([fd], [], [], tick)
            if rlist:
                ch = os.read(fd, 1).decode("utf-8", errors="ignore")
                if ch in ("q", "Q", "\x03"):
                    break
                elif ch in ("s", "S"):
                    now_on = set_stealth(cfg, not is_stealth(cfg))
                    flash_msg = f"Sleep mode {'ON (paused)' if now_on else 'OFF (awake)'}"
                    flash_until = time.monotonic() + 3.0
                    last_snap_t = 0.0
                elif ch in ("a", "A"):
                    if is_stealth(cfg):
                        set_stealth(cfg, False)
                    started = ensure_supervisor_running(cfg)
                    flash_msg = "Supervisor started" if started else "Supervisor already awake"
                    flash_until = time.monotonic() + 3.0
                    last_snap_t = 0.0
                elif ch in ("n", "N"):
                    now_n = set_wave_notify_enabled(cfg, not is_wave_notify_enabled(cfg))
                    flash_msg = f"New-wave notifications: {'ON' if now_n else 'OFF'}"
                    flash_until = time.monotonic() + 3.0
                    last_snap_t = 0.0
                elif ch in ("v", "V"):
                    show_noise = not show_noise
                    flash_msg = f"Noise filter: {'showing all' if show_noise else 'hiding solver/lint fails'}"
                    flash_until = time.monotonic() + 3.0
                elif ch in ("c", "C"):
                    calm = not calm
                    flash_msg = f"Calm mode: {'ON (no effects)' if calm else 'OFF (animations on)'}"
                    flash_until = time.monotonic() + 3.0
                elif ch in ("e", "E"):
                    out_p = cfg.root / f"receipts_{time.strftime('%Y%m%d_%H%M%S')}.jsonl"
                    led = Ledger(cfg.ledger_path)
                    try:
                        n = led.export_jsonl(out_p)
                    finally:
                        led.close()
                    flash_msg = f"Exported {n} receipts to {out_p.name}"
                    flash_until = time.monotonic() + 4.0
                elif ch in ("k", "K"):
                    stopped = stop_supervisor(cfg)
                    flash_msg = f"Stopped {len(stopped)} daemon(s)" if stopped else "No running supervisor found"
                    flash_until = time.monotonic() + 4.0
                    last_snap_t = 0.0
    finally:
        mon.stop()
        termios.tcsetattr(fd, termios.TCSADRAIN, old_attrs)
        out.write("\x1b[?25h\x1b[?1049l")
        out.flush()
    return 0
