"""Shipping live terminal TUI for Zama (Python stdlib curses, zero dependencies).

Displays:
- Per-unit pipeline stage bars (`gen > queue > check > submit > pr`) with 150s active TTL and 10m done retention
- Local system telemetry (CPU load, RAM, active Lean processes, daemon health, STEALTH badge)
- Gap Race summary (our submissions vs rival PRs when `gh` is available)
- Interactive hotkeys: [q] quit · [s] stealth on/off · [r] refresh · [e] export JSONL · [v] verbose
"""
from __future__ import annotations

import datetime
import json
import os
import re
import select
import shutil
import subprocess
import sys
import termios
import time
import tty
from pathlib import Path
from typing import Any

from .config import Config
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

# Shipping 256-color palette: black screen, grey structure, white data, red accent, green only for live/shipped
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

ACTIVE_TTL_SECS = 150.0  # Auto-expire stale in-flight rows after 2m30s
DONE_TTL_SECS = 600.0    # Keep completed rows visible for 10m
TERMINAL_STATUSES = frozenset({
    "verified", "submitted", "pr_exists", "lean_fail", "lint_fail", "solver_fail",
    "submit_fail", "hypothesis_failed", "registered", "killed", "would_kill",
})
PHASE_INDEX = {
    "gen": 0, "solve": 0,
    "queue": 1,
    "check": 2, "lean": 2,
    "submit": 3,
    "pr": 4, "done": 4,
}


def render_stage_bar(phase: str, status: str) -> str:
    """Render a compact 5-stage Shipping bar: gen -> queue -> check -> submit -> pr."""
    idx = PHASE_INDEX.get(phase, 0)
    if status in ("verified", "submitted"):
        idx = 4
    done_fail = status in ("lean_fail", "lint_fail", "solver_fail", "submit_fail", "hypothesis_failed")
    segs: list[str] = []
    for i in range(5):
        if i < idx:
            segs.append("━━━")
        elif i == idx:
            if status in ("verified", "submitted"):
                segs.append("━━●")
            elif done_fail:
                segs.append("━━✗")
            else:
                segs.append("━━○")
        else:
            segs.append("───")
    return "".join(segs)


def _read_recent_events(events_path: Path, limit: int = 200) -> list[dict[str, Any]]:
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
    """Return currently active (non-terminal) units, auto-expiring stale rows older than ttl_s."""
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
    """Return merged unit rows for the Shipping table (active first, then recent completed)."""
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
    """Return (used_gb, total_gb) best-effort across macOS and Linux."""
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
            used_pages = _pages("Pages active") + _pages("Pages wired down") + _pages("Pages occupied by compressor")
            return round((used_pages * page_sz) / (1024 ** 3), 1), round(tot_b / (1024 ** 3), 1)
        meminfo = Path("/proc/meminfo")
        if meminfo.is_file():
            kv: dict[str, int] = {}
            for line in meminfo.read_text(encoding="utf-8").splitlines():
                parts = line.split()
                if len(parts) >= 2 and parts[1].isdigit():
                    kv[parts[0].rstrip(":")] = int(parts[1])
            tot_kb = kv.get("MemTotal", 0)
            avail_kb = kv.get("MemAvailable", kv.get("MemFree", 0))
            if tot_kb > 0:
                return round((tot_kb - avail_kb) / (1024 ** 2), 1), round(tot_kb / (1024 ** 2), 1)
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


def compute_gap_race(
    our_handle: str,
    prs: list[dict[str, Any]],
) -> list[dict[str, Any]]:
    """Compare our PR creation times vs rival PRs for the same unit_id (`LEAD`, `BEHIND`, `ALONE`)."""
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
        "SELECT COUNT(*) AS n FROM receipts WHERE status IN ('verified', 'submitted') AND created_at >= ?",
        (cutoff,),
    ).fetchone()
    row_s = ledger._conn.execute(
        "SELECT COUNT(*) AS n FROM receipts WHERE status = 'submitted' AND created_at >= ?",
        (cutoff,),
    ).fetchone()
    return int(row_v["n"]), int(row_s["n"])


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
    "VERIFIED": ("pr", "verified", False),
    "SUBMITTED": ("pr", "submitted", False),
    "PR_EXISTS": ("submit", "pr_exists", False),
    "FAILED_PERMANENT": ("check", "lean_fail", False),
}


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


def collect_snapshot(cfg: Config) -> dict[str, Any]:
    reg = SolverRegistry(cfg.root / "solvers", auto_waves_path=cfg.runs_dir / "auto_waves.json")
    ledger = Ledger(cfg.ledger_path)
    try:
        summary = ledger.summary()
        v_hr, s_hr = _throughput_last_hour(ledger)
        recent_receipts = ledger.recent(8)
        sql_units = ledger.recent_units(done_window_s=DONE_TTL_SECS, limit=30)
        zerodays = len(ledger.list_waves("ZERODAY"))
        nodes = ledger.list_nodes()
    finally:
        ledger.close()
    raw_events = _read_recent_events(cfg.runs_dir / "events.jsonl", limit=200)
    if sql_units:
        active_units, pipeline_rows = _rows_from_ledger_units(sql_units, time.time())
    else:
        active_units = extract_active_units(raw_events)
        pipeline_rows = extract_pipeline_rows(raw_events)
    events = list(reversed(raw_events))[:18]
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
        "summary": summary,
        "active": active_units,
        "pipeline_rows": pipeline_rows,
        "events": events,
        "recent_receipts": recent_receipts,
        "pids": pids,
        "zerodays": zerodays,
        "nodes": nodes,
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
    stealth_tag = "STEALTH:ON" if snap["stealth"] else "LIVE"
    fleet_str = " ".join(
        f"{n['name']}:{'UP' if n.get('healthy') else 'COOL'}" for n in snap.get("nodes", [])
    ) or "local"
    lines = [
        (
            f"ZAMA SHIPPING [{snap['time']}] [{snap['verbatim_state']}]  solvers={snap['solvers']}+{snap['auto_routes']}  "
            f"active={len(snap['active'])}  uncovered={snap.get('zerodays', 0)}  "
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
            f"LEAN_FAIL: {by_st.get('lean_fail', 0):<5d} "
            f"LINT_FAIL: {by_st.get('lint_fail', 0):<5d} "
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


def _vis_len(s: str) -> int:
    return len(_ANSI_RE.sub("", s))


def _pad(s: str, width: int) -> str:
    vl = _vis_len(s)
    if vl >= width:
        return s
    return s + " " * (width - vl)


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


def _rule(host: str, cmd: str, width: int) -> str:
    head = f"{D}── {G}{host}{D} $ {W}{cmd} {D}"
    rem = max(2, width - _vis_len(head))
    return f"{head}{'─' * rem}{RST}"


def _dur(secs: float) -> str:
    s = max(0, int(secs))
    if s < 60:
        return f"{s}s"
    if s < 3600:
        return f"{s // 60}m{s % 60:02d}s"
    return f"{s // 3600}h{(s % 3600) // 60:02d}m"


def _ansi_track(phase: str, status: str, elapsed: float, is_active: bool, frame: int) -> str:
    sw = 7
    idx = PHASE_INDEX.get(phase, 0)
    if status in ("verified", "submitted"):
        idx = 4
    done_ok = status in ("verified", "submitted")
    done_fail = status in ("lean_fail", "lint_fail", "solver_fail", "submit_fail", "hypothesis_failed", "pr_exists")
    segs: list[str] = []
    for i in range(5):
        if done_ok:
            segs.append(f"{OK}{'━' * sw}")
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
            frac = min(0.92, max(0.15, elapsed / 30.0)) if is_active else 0.5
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
) -> list[str]:
    by_st = snap["summary"]["by_status"]
    sys_info = snap["sys"]
    sup_up = bool(snap.get("supervisor_up", is_supervisor_running(cfg)))
    stealth = bool(snap["stealth"])
    v_state = str(snap.get("verbatim_state", "IDLE"))
    v_reason = str(snap.get("verbatim_reason", ""))
    wave_notify = bool(snap.get("wave_notify", True))
    if v_state == "WORKING":
        state_s = f"{OK}{BLD}● WORKING{RST}"
    elif v_state == "SLEEPING":
        state_s = f"{AM}{BLD}◐ SLEEPING{RST}"
    elif v_state == "OFFLINE":
        state_s = f"{RB}{BLD}■ OFFLINE{RST}"
    elif v_state in ("DESK_ERROR", "STALLED"):
        state_s = f"{R}{BLD}▲ {v_state}{RST}"
    else:
        state_s = f"{W}{BLD}○ {v_state}{RST}"
    sup_s = f"{OK}●{RST} {G}supervisor{RST}" if sup_up else f"{RB}○ stopped{RST}"
    notif_s = f"{OK}alerts:ON{RST}" if wave_notify else f"{D}alerts:OFF{RST}"
    daemons = [
        f"{OK if v.get('pid') else R}{k}{RST}"
        for k, v in snap.get("pids", {}).items()
    ]
    daemons_s = f"{D}·{RST}".join(daemons)

    # Header (exact Shipping 2-line style + verbatim status banner)
    left1 = (
        f" {RB}▍{RST}{W}{BLD}zama{RST}  {G}autonomous race{RST}   {state_s}   "
        f"{G}solvers{RST} {W}{snap['solvers']}{D}+{PC}{snap['auto_routes']}{RST}   {sup_s}   {notif_s}"
        + (f"  {daemons_s}" if daemons_s else "")
    )
    right1 = f"{W}{BLD}{snap['time']}{RST} "
    out: list[str] = [f"{_pad(left1, max(1, width - _vis_len(right1)))}{right1}"]

    rows = snap["pipeline_rows"]
    if not show_noise:
        rows = [r for r in rows if r.get("status") not in ("solver_fail", "lint_fail")]
    n_gen = sum(1 for r in snap["active"] if r.get("phase") in ("gen", "solve"))
    n_que = sum(1 for r in snap["active"] if r.get("phase") == "queue")
    n_chk = sum(1 for r in snap["active"] if r.get("phase") in ("check", "lean"))
    n_sub = sum(1 for r in snap["active"] if r.get("phase") == "submit")
    fleet_s = " ".join(
        f"{OK if n.get('healthy') else AM}{n['name']}{RST}" for n in snap.get("nodes", [])
    ) or f"{W}local{RST}"
    zd = int(snap.get("zerodays", 0))
    zd_s = f"{PC}{BLD}{zd}{RST}" if zd else f"{G}0{RST}"
    line2 = (
        f" {R}>{RST} {W}{BLD}{n_chk}{RST} {G}compiling{RST}  "
        f"{W}{BLD}{n_gen}{RST} {G}generating{RST}  "
        f"{W}{BLD}{n_que}{RST} {G}queued{RST}  "
        f"{W}{BLD}{n_sub}{RST} {G}submitting{RST}   "
        f"{G}verified{RST} {OK}{BLD}{snap['verified_hr']}{RST}{G}/h{RST} {D}·{RST} "
        f"{G}PRs{RST} {OK}{BLD}{snap['submitted_hr']}{RST}{G}/h{RST}   "
        f"{G}zerodays{RST} {zd_s}   {G}fleet{RST} {fleet_s}"
    )
    out.append(line2)
    # Verbatim status line (why working or why idle)
    v_col = OK if v_state == "WORKING" else (AM if v_state in ("SLEEPING", "STARTING") else (R if v_state in ("OFFLINE", "DESK_ERROR", "STALLED") else W))
    wave_alert = snap.get("last_wave_alert") or {}
    wave_badge = ""
    if wave_alert and (time.time() - float(wave_alert.get("ts") or 0.0)) < 1800:
        wave_badge = f"   {PC}{BLD}[NEW WAVE {wave_alert.get('kind', '')} · {wave_alert.get('count', 0)}u]{RST}"
    out.append(f" {G}status{RST} {v_col}{v_reason}{RST}{wave_badge}")
    out.append("")

    # Responsive 2-column (wide >= 145) or stacked layout
    two = width >= 145
    sw = max(46, min(64, width - 98)) if two else width
    mw = (width - sw - 2) if two else width
    body_h = max(6, height - len(out) - 1)

    # Side panels: host telemetry + scoreboard
    side: list[str] = []
    side.append(_rule("zama@local", "top", sw))
    load_ratio = min(1.0, float(sys_info["load1"]) / max(1, int(sys_info["cpus"])))
    bar_w = max(10, min(24, sw - 34))
    filled = int(round(load_ratio * bar_w))
    lcol = RB if load_ratio > 0.85 else (AM if load_ratio > 0.6 else OK)
    load_bar = f"{lcol}{'█' * filled}{D}{'░' * (bar_w - filled)}{RST}"
    side.append(f" {G}load{RST}  {load_bar} {W}{BLD}{sys_info['load1']:.2f}{RST}{G}/{sys_info['cpus']}cpu{RST}  {G}lean{RST} {W}{sys_info['lean_procs']}{RST}")
    mem_u = float(sys_info.get("mem_used_gb") or 0.0)
    mem_t = float(sys_info.get("mem_total_gb") or 0.0)
    if mem_t > 0:
        mr = min(1.0, mem_u / mem_t)
        mf = int(round(mr * bar_w))
        mcol = RB if mr > 0.88 else (AM if mr > 0.72 else OK)
        mbar = f"{mcol}{'█' * mf}{D}{'░' * (bar_w - mf)}{RST}"
        side.append(f" {G}mem {RST}  {mbar} {W}{BLD}{mem_u:.1f}{RST}{G}/{mem_t:.0f}G{RST}")
    rt = snap.get("runtime") or {}
    side.append(
        f" {G}board{RST} {W}{rt.get('board_open', 0)}{RST}{G} open · {W}{rt.get('board_claimed_or_pr', 0)}{RST}{G} PRs · "
        f"{PC if rt.get('board_uncovered', 0) else G}{rt.get('board_uncovered', 0)}{RST}{G} uncov{RST}"
    )
    side.append(f" {G}fleet{RST} {fleet_s}   {G}lock{RST} {OK + 'held' if sup_up else D + 'idle'}{RST}")
    side.append("")

    side.append(_rule("zama@local", "./scoreboard --all", sw))
    side.append(
        f" {G}shipped{RST} {OK}{BLD}{by_st.get('submitted', 0)}{RST} {G}PRs{RST}  "
        f"{D}·{RST}  {G}verified{RST} {W}{BLD}{by_st.get('verified', 0)}{RST}  "
        f"{D}·{RST}  {G}total{RST} {W}{snap['summary']['total']}{RST}"
    )
    side.append(
        f" {G}fails{RST}   {R}{by_st.get('lean_fail', 0)}{RST} {G}lean{RST} {D}·{RST} "
        f"{AM}{by_st.get('lint_fail', 0)}{RST} {G}lint{RST} {D}·{RST} "
        f"{D}{by_st.get('solver_fail', 0)} solver{RST}   "
        f"{G}zerodays{RST} {zd_s}"
    )
    if not two:
        side.append("")

    # Main panels: pipeline bars + live event log
    main_h = body_h if two else max(6, body_h - len(side))
    mainb: list[str] = []
    stage_hdr = "".join(f"{s:<7}" for s in STAGES)
    mainb.append(_rule("zama@local", "watch -n1 pipeline", mw))
    mainb.append(f"   {D}{'unit':<15} {'solver':<10} {stage_hdr}  {'doing':<11} {'elapsed':>7}  detail{RST}")

    room = max(4, main_h - 4)
    log_min = min(5, max(2, room // 3))
    pipe_room = max(2, room - log_min)
    shown = min(len(rows), max(1, pipe_room - 1))
    for r in rows[:shown]:
        st = str(r.get("status", ""))
        ph = str(r.get("phase", ""))
        is_act = bool(r.get("_is_active"))
        el = float(r.get("_elapsed", 0.0))
        if is_act:
            lead = f"{RB}{SPIN[frame % len(SPIN)]}{RST}"
            uc = W
        elif st in ("verified", "submitted"):
            lead = f"{OK}✓{RST}"
            uc = G
        elif st in ("lean_fail", "lint_fail", "solver_fail", "submit_fail", "hypothesis_failed"):
            lead = f"{R}✗{RST}"
            uc = G
        else:
            lead = f"{G}·{RST}"
            uc = G
        track = _ansi_track(ph, st, el, is_act, frame)
        st_col = OK if st in ("verified", "submitted") else (R if "fail" in st else (W if is_act else G))
        raw_det = " ".join(str(r.get("detail", "")).split())
        detail = f"{str(r.get('worker', ''))} {raw_det}".strip()
        mainb.append(
            f" {lead} {uc}{str(r.get('unit_id', '')):<15}{RST} {G}{str(r.get('solver', '')):<10}{RST} "
            f"{track}  {st_col}{st:<11}{RST} {W}{_dur(el):>7}{RST}  {G}{detail}{RST}"
        )
    if not rows:
        mainb.append(f"   {G}nothing in flight — waiting for matching board units{RST}")
    elif len(rows) > shown:
        mainb.append(f"   {D}+{len(rows) - shown} more units{RST}")
    mainb.append("")

    # Event log tail
    mainb.append(_rule("zama@local", "tail -f events" + (" --all" if show_noise else ""), mw))
    log_room = max(0, main_h - len(mainb))
    evs = [
        e for e in reversed(snap.get("events", []))
        if show_noise or e.get("status") not in ("solver_fail", "lint_fail")
    ]
    for e in evs[-log_room:]:
        st = str(e.get("status", ""))
        col = OK if st in ("verified", "submitted", "registered") else (R if "fail" in st or st == "killed" else (AM if st == "restarting" else G))
        gl = "✓" if st in ("verified", "submitted") else ("✗" if "fail" in st else "›")
        det_one = " ".join(str(e.get("detail", "")).split())
        mainb.append(
            f" {D}{str(e.get('ts', '')):<8}{RST} {D}{str(e.get('worker', '')):<6}{RST} "
            f"{col}{gl}{RST} {W}{str(e.get('unit_id', '')):<15}{RST} {col}{st:<12}{RST} {G}{det_one}{RST}"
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
            f"{D} q quit · s sleep/wake · a start/awake · k stop all · n wave alerts "
            f"· v {'hide' if show_noise else 'show'} noise · e export{RST}"
        )
    out.append(footer)
    return [_fit(line, width) + "\x1b[K" for line in out]


def run_tui(cfg: Config, refresh_s: float = 1.0) -> int:
    """Shipping-grade raw ANSI 256-color diff TUI (zero curses flicker, exact Shipping visual language)."""
    fd = sys.stdin.fileno()
    old_attrs = termios.tcgetattr(fd)
    out = sys.stdout
    prev_lines: list[str] = []
    prev_size = (0, 0)
    frame = 0
    show_noise = True
    flash_msg = ""
    flash_until = 0.0
    last_snap_t = 0.0
    snap = collect_snapshot(cfg)
    last_seen_wave_ts = float((snap.get("last_wave_alert") or {}).get("ts") or 0.0)

    try:
        tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[2J")
        out.flush()
        while True:
            now = time.monotonic()
            if now - last_snap_t >= max(0.25, refresh_s):
                snap = collect_snapshot(cfg)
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

            ts = shutil.get_terminal_size((140, 40))
            w, h = ts.columns, ts.lines
            if (w, h) != prev_size:
                out.write("\x1b[2J")
                prev_lines = []
                prev_size = (w, h)

            lines = _render_ansi_frame(
                cfg, snap, width=w, height=h, frame=frame, show_noise=show_noise, flash_msg=flash_msg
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

            # 100ms tick when active units are spinning, 250ms when idle (matches Shipping)
            tick = 0.10 if snap["active"] else 0.25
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
                elif ch in ("e", "E"):
                    out_p = cfg.root / f"receipts_{time.strftime('%Y%m%d_%H%M%S')}.jsonl"
                    led = Ledger(cfg.ledger_path)
                    try:
                        n = led.export_jsonl(out_p)
                    finally:
                        led.close()
                    flash_msg = f"Exported {n} receipts -> {out_p.name}"
                    flash_until = time.monotonic() + 4.0
                elif ch in ("k", "K"):
                    _ok, msg = stop_supervisor(cfg)
                    flash_msg = msg
                    flash_until = time.monotonic() + 4.0
                    last_snap_t = 0.0
                elif ch in ("r", "R"):
                    last_snap_t = 0.0
                    flash_msg = "Refreshed"
                    flash_until = time.monotonic() + 2.0
    finally:
        out.write("\x1b[?25h\x1b[?1049l")
        out.flush()
        termios.tcsetattr(fd, termios.TCSADRAIN, old_attrs)
    return 0
