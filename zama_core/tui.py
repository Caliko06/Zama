"""Shipping live terminal TUI for Zama (Python stdlib curses, zero dependencies).

Displays:
- Per-unit pipeline stage bars (`gen > queue > check > submit > pr`) with 150s active TTL and 10m done retention
- Local system telemetry (CPU load, RAM, active Lean processes, daemon health, STEALTH badge)
- Gap Race summary (our submissions vs rival PRs when `gh` is available)
- Interactive hotkeys: [q] quit · [s] stealth on/off · [r] refresh · [e] export JSONL · [v] verbose
"""
from __future__ import annotations

import curses
import datetime
import json
import os
import re
import subprocess
import time
from pathlib import Path
from typing import Any

from .config import Config
from .ledger import Ledger
from .registry import SolverRegistry
from .vigia import is_stealth, set_stealth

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
    return {"load1": round(load1, 2), "cpus": os.cpu_count() or 1, "lean_procs": lean_procs}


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
    return {
        "time": time.strftime("%H:%M:%S"),
        "solvers": len(reg.solvers),
        "auto_routes": len(reg.auto_routes),
        "stealth": is_stealth(cfg),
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
            f"ZAMA SHIPPING [{snap['time']}] [{stealth_tag}]  solvers={snap['solvers']}+{snap['auto_routes']}  "
            f"active={len(snap['active'])}  zerodays={snap.get('zerodays', 0)}  "
            f"verified/h={snap['verified_hr']}  submitted/h={snap['submitted_hr']}"
        ),
        (
            f"HOST load={sys_info['load1']}/{sys_info['cpus']}cpu  lean={sys_info['lean_procs']}  "
            f"fleet=[{fleet_str}]  daemons=[{daemons}]"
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


def run_tui(cfg: Config, refresh_s: float = 1.0) -> int:
    """Interactive Shipping curses dashboard (`q` quit, `s` stealth, `r` refresh, `e` export, `v` verbose)."""

    def _draw(stdscr: Any) -> None:
        try:
            curses.curs_set(0)
        except curses.error:
            pass
        stdscr.nodelay(True)
        stdscr.timeout(int(refresh_s * 1000))
        if curses.has_colors():
            curses.start_color()
            curses.use_default_colors()
            curses.init_pair(1, curses.COLOR_GREEN, -1)
            curses.init_pair(2, curses.COLOR_CYAN, -1)
            curses.init_pair(3, curses.COLOR_YELLOW, -1)
            curses.init_pair(4, curses.COLOR_RED, -1)
            curses.init_pair(5, curses.COLOR_WHITE, curses.COLOR_BLUE)

        flash_msg = ""
        show_noise = True
        while True:
            stdscr.erase()
            h, w = stdscr.getmaxyx()
            snap = collect_snapshot(cfg)
            by_st = snap["summary"]["by_status"]
            sys_info = snap["sys"]
            stealth_tag = "STEALTH" if snap["stealth"] else "LIVE"

            header = (
                f" ZAMA SHIPPING [{snap['time']}] [{stealth_tag}] | solvers={snap['solvers']}+{snap['auto_routes']} | "
                f"active={len(snap['active'])} | v/h={snap['verified_hr']} s/h={snap['submitted_hr']} | "
                f"[q]uit [s]tealth [e]xport [v]erbose "
            )
            stdscr.addnstr(0, 0, header.ljust(w), w - 1, curses.color_pair(5) | curses.A_BOLD)

            stats = (
                f" VERIFIED {by_st.get('verified', 0)}  SUBMITTED {by_st.get('submitted', 0)}  "
                f"LEAN_FAIL {by_st.get('lean_fail', 0)}  LINT_FAIL {by_st.get('lint_fail', 0)}  "
                f"LOAD {sys_info['load1']}/{sys_info['cpus']}cpu  LEAN {sys_info['lean_procs']}"
            )
            stdscr.addnstr(2, 0, stats, w - 1, curses.A_BOLD)
            stdscr.addnstr(3, 0, "-" * max(1, w - 1), w - 1)

            row_y = 4
            col_hdr = f" {'UNIT':16s} {'SOLVER':10s} {'gen  que  chk  sub  pr':18s} {'STATUS':12s} {'ELAPSED':>7s}  DETAIL"
            stdscr.addnstr(row_y, 0, col_hdr, w - 1, curses.color_pair(2) | curses.A_BOLD)
            row_y += 1

            rows = snap["pipeline_rows"]
            if not show_noise:
                rows = [r for r in rows if r.get("status") not in ("solver_fail", "lint_fail")]
            if rows:
                for r in rows:
                    if row_y >= h - 3:
                        break
                    st = str(r.get("status", ""))
                    bar = render_stage_bar(str(r.get("phase", "")), st)
                    col = curses.color_pair(2)
                    if st in ("verified", "submitted"):
                        col = curses.color_pair(1) | curses.A_BOLD
                    elif st in ("lint_fail", "solver_fail"):
                        col = curses.color_pair(3)
                    elif st in ("lean_fail", "submit_fail", "hypothesis_failed"):
                        col = curses.color_pair(4)
                    line = (
                        f" {str(r.get('unit_id','')):16s} {str(r.get('solver','')):10s} {bar:18s} "
                        f"{st:12s} {r.get('_elapsed', 0.0):6.1f}s  {str(r.get('worker',''))} {str(r.get('detail',''))}"
                    )
                    stdscr.addnstr(row_y, 0, line, w - 1, col)
                    row_y += 1
            else:
                stdscr.addnstr(row_y, 1, "No active units yet. Start `./zama ship` or `./zama race`.", w - 2)

            if flash_msg and h > 2:
                stdscr.addnstr(h - 1, 0, f" {flash_msg}", w - 1, curses.color_pair(1))

            stdscr.refresh()
            ch = stdscr.getch()
            if ch in (ord("q"), ord("Q")):
                break
            elif ch in (ord("s"), ord("S")):
                now_on = set_stealth(cfg, not is_stealth(cfg))
                flash_msg = f"Stealth mode {'ON (paused)' if now_on else 'OFF (active)'}"
            elif ch in (ord("v"), ord("V")):
                show_noise = not show_noise
                flash_msg = f"Noise filter: {'showing all' if show_noise else 'hiding solver/lint fails'}"
            elif ch in (ord("e"), ord("E")):
                out = cfg.root / f"receipts_{time.strftime('%Y%m%d_%H%M%S')}.jsonl"
                led = Ledger(cfg.ledger_path)
                try:
                    n = led.export_jsonl(out)
                finally:
                    led.close()
                flash_msg = f"Exported {n} receipts -> {out.name}"
            elif ch in (ord("r"), ord("R")):
                flash_msg = "Refreshed"

    curses.wrapper(_draw)
    return 0
