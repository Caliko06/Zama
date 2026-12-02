"""Live terminal TUI dashboard for Zama (Python stdlib curses, zero dependencies)."""
from __future__ import annotations

import curses
import json
import time
from pathlib import Path
from typing import Any

from .config import Config
from .ledger import Ledger
from .registry import SolverRegistry


ACTIVE_TTL_SECS = 150.0  # Auto-expire stale in-flight rows after 2m30s
TERMINAL_STATUSES = frozenset({
    "verified", "submitted", "lean_fail", "lint_fail", "solver_fail",
    "submit_fail", "hypothesis_failed", "registered", "killed", "would_kill",
})


def _read_recent_events(events_path: Path, limit: int = 80) -> list[dict[str, Any]]:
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


def extract_active_units(events: list[dict[str, Any]], now: float | None = None, ttl_s: float = ACTIVE_TTL_SECS) -> list[dict[str, Any]]:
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


def collect_snapshot(cfg: Config) -> dict[str, Any]:
    reg = SolverRegistry(cfg.root / "solvers")
    ledger = Ledger(cfg.ledger_path)
    try:
        summary = ledger.summary()
        v_hr, s_hr = _throughput_last_hour(ledger)
        recent_receipts = ledger.recent(8)
    finally:
        ledger.close()
    raw_events = _read_recent_events(cfg.runs_dir / "events.jsonl", limit=120)
    active_units = extract_active_units(raw_events)
    events = list(reversed(raw_events))[:18]
    pids = _read_pids(cfg.runs_dir / "pids.json")
    return {
        "time": time.strftime("%H:%M:%S"),
        "solvers": len(reg.solvers),
        "verified_hr": v_hr,
        "submitted_hr": s_hr,
        "summary": summary,
        "active": active_units,
        "events": events,
        "recent_receipts": recent_receipts,
        "pids": pids,
    }


def render_snapshot_text(cfg: Config) -> str:
    """Plain-text snapshot renderer (for non-TTY terminals and automated tests)."""
    snap = collect_snapshot(cfg)
    s = snap["summary"]
    by_st = s["by_status"]
    daemons = " ".join(
        f"{k}:{'UP' if v.get('pid') else 'DOWN'}" for k, v in snap["pids"].items()
    ) or "manual"
    lines = [
        f"ZAMA LIVE  [{snap['time']}]  solvers={snap['solvers']}  active={len(snap['active'])}  verified/h={snap['verified_hr']}  submitted/h={snap['submitted_hr']}  [{daemons}]",
        "-" * 78,
        (
            f"VERIFIED: {by_st.get('verified', 0):<5d} "
            f"SUBMITTED: {by_st.get('submitted', 0):<5d} "
            f"LEAN_FAIL: {by_st.get('lean_fail', 0):<5d} "
            f"LINT_FAIL: {by_st.get('lint_fail', 0):<5d} "
            f"SOLVER_FAIL: {by_st.get('solver_fail', 0):<5d}"
        ),
        "-" * 78,
        "LIVE EVENTS:",
    ]
    if snap["events"]:
        for ev in snap["events"][:10]:
            lines.append(
                f"  {ev.get('ts','')}  {ev.get('worker',''):3s}  {ev.get('unit_id',''):15s}  "
                f"{ev.get('solver',''):10s}  {ev.get('status',''):11s}  {ev.get('elapsed_s',0):5.1f}s  {ev.get('detail','')[:40]}"
            )
    else:
        lines.append("  (no live race events yet — run `./zama race` in another terminal)")
    return "\n".join(lines)


def run_tui(cfg: Config, refresh_s: float = 1.0) -> int:
    """Interactive curses dashboard (`q` quit, `r` refresh, `e` export JSONL)."""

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
        while True:
            stdscr.erase()
            h, w = stdscr.getmaxyx()
            snap = collect_snapshot(cfg)
            by_st = snap["summary"]["by_status"]

            header = (
                f" ZAMA LIVE [{snap['time']}] | solvers={snap['solvers']} | "
                f"verified/h={snap['verified_hr']} | submitted/h={snap['submitted_hr']} | "
                f"[q] quit  [r] refresh  [e] export "
            )
            stdscr.addnstr(0, 0, header.ljust(w), w - 1, curses.color_pair(5) | curses.A_BOLD)

            stats = (
                f" VERIFIED {by_st.get('verified', 0)}   "
                f"SUBMITTED {by_st.get('submitted', 0)}   "
                f"LEAN_FAIL {by_st.get('lean_fail', 0)}   "
                f"LINT_FAIL {by_st.get('lint_fail', 0)}   "
                f"SOLVER_FAIL {by_st.get('solver_fail', 0)}   "
                f"TOTAL {snap['summary']['total']}"
            )
            stdscr.addnstr(2, 0, stats, w - 1, curses.A_BOLD)
            stdscr.addnstr(3, 0, "-" * max(1, w - 1), w - 1)

            row_y = 4
            stdscr.addnstr(row_y, 0, " LIVE RACE STREAM", w - 1, curses.color_pair(2) | curses.A_BOLD)
            row_y += 1
            if snap["events"]:
                for ev in snap["events"]:
                    if row_y >= h - 3:
                        break
                    st = str(ev.get("status", ""))
                    col = curses.color_pair(2)
                    if st in ("verified", "submitted"):
                        col = curses.color_pair(1) | curses.A_BOLD
                    elif st in ("lint_fail", "solver_fail"):
                        col = curses.color_pair(3)
                    elif st in ("lean_fail", "submit_fail", "hypothesis_failed"):
                        col = curses.color_pair(4)
                    line = (
                        f" {ev.get('ts',''):8s}  {ev.get('worker',''):3s}  {ev.get('unit_id',''):16s}  "
                        f"{ev.get('solver',''):10s}  {st:12s}  {ev.get('elapsed_s',0):6.1f}s  {ev.get('detail','')}"
                    )
                    stdscr.addnstr(row_y, 0, line, w - 1, col)
                    row_y += 1
            else:
                stdscr.addnstr(row_y, 1, "No live events yet. Start `./zama race` in another terminal.", w - 2)

            if flash_msg and h > 2:
                stdscr.addnstr(h - 1, 0, f" {flash_msg}", w - 1, curses.color_pair(1))

            stdscr.refresh()
            ch = stdscr.getch()
            if ch in (ord("q"), ord("Q")):
                break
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
