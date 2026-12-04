"""Parallel race engine (board scanner + claimed PR filter + concurrent solver/Lean pool)."""
from __future__ import annotations

import hashlib
import json
import os
import queue
import re
import subprocess
import threading
import time
import urllib.request
from itertools import count
from pathlib import Path
from typing import Any

from .config import Config
from .fleet import FleetHealth, RemoteSubmitBridge, parse_fleet_spec, run_remote_solver, select_node
from .ledger import Ledger, Receipt, sha256_file, sha256_text
from .registry import SolverRegistry, row_statement_text, row_unit_id
from .status import build_poll_reason, write_runtime_status
from .upstream import UpstreamBridge, fetch_open_pr_units_rest, prelint_lean

DEFAULT_BOARD_URL = "https://pequalnp.com/desk/board"
DEFAULT_UNIT_URL = "https://pequalnp.com/desk/unit/{unit_id}"
DEFAULT_UPSTREAM_GH = "open-goat/pequalnp-proofs"


class EventLog:
    """Thread-safe append-only JSONL event stream consumed by `./zama ui`."""

    def __init__(self, path: Path) -> None:
        self.path = path
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self._lock = threading.Lock()

    def emit(
        self,
        *,
        worker: str,
        unit_id: str,
        solver: str,
        phase: str,
        status: str,
        elapsed_s: float = 0.0,
        detail: str = "",
    ) -> None:
        ev = {
            "ts": time.strftime("%H:%M:%S", time.localtime()),
            "epoch": round(time.time(), 2),
            "worker": worker,
            "unit_id": unit_id,
            "solver": solver,
            "phase": phase,
            "status": status,
            "elapsed_s": round(elapsed_s, 2),
            "detail": detail[:240],
        }
        line = json.dumps(ev, sort_keys=True) + "\n"
        with self._lock:
            with self.path.open("a", encoding="utf-8") as f:
                f.write(line)


def fetch_board(
    board_source: str | None = None,
    timeout_s: int = 20,
    *,
    cache_path: Path | None = None,
    cache_ttl_s: float = 0.0,
) -> list[dict[str, Any]]:
    """Load open units from a local JSON file, shared cache, or pequalnp.com/desk/board."""
    if board_source and Path(board_source).is_file():
        data = json.loads(Path(board_source).read_text(encoding="utf-8"))
    elif cache_path is not None and cache_ttl_s > 0 and cache_path.is_file():
        age = time.time() - cache_path.stat().st_mtime
        if age <= cache_ttl_s:
            try:
                data = json.loads(cache_path.read_text(encoding="utf-8"))
            except Exception:
                data = None
        else:
            data = None
        if data is None:
            url = board_source or DEFAULT_BOARD_URL
            req = urllib.request.Request(url, headers={"User-Agent": "Zama/1.4"})
            with urllib.request.urlopen(req, timeout=timeout_s) as resp:
                raw = resp.read().decode("utf-8")
            data = json.loads(raw)
            try:
                cache_path.parent.mkdir(parents=True, exist_ok=True)
                tmp = cache_path.with_suffix(".tmp")
                tmp.write_text(raw, encoding="utf-8")
                os.replace(tmp, cache_path)
            except Exception:
                pass
    else:
        url = board_source or DEFAULT_BOARD_URL
        req = urllib.request.Request(url, headers={"User-Agent": "Zama/1.4"})
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            raw = resp.read().decode("utf-8")
        data = json.loads(raw)
        if cache_path is not None:
            try:
                cache_path.parent.mkdir(parents=True, exist_ok=True)
                tmp = cache_path.with_suffix(".tmp")
                tmp.write_text(raw, encoding="utf-8")
                os.replace(tmp, cache_path)
            except Exception:
                pass

    if isinstance(data, list):
        return [x for x in data if isinstance(x, dict)]
    if isinstance(data, dict):
        for key in ("units", "gaps", "rows", "items", "open"):
            val = data.get(key)
            if isinstance(val, list):
                return [x for x in val if isinstance(x, dict)]
        if any(k in data for k in ("id", "unit_id", "statement", "template")):
            return [data]
    return []


def desk_dead_reason(unit_id: str, data: Any) -> str:
    """Classify a raw /desk/row response: '' if the gap is still open, else why it is dead.

    Measured 2026-12-03: this verdict caught 267/267 ledger PR_EXISTS units that the
    400-PR GitHub window missed (246 'checked', 18 'pr', 3 'reserved' not counted here).
    """
    if not isinstance(data, dict) or "gaps" not in data:
        return ""
    gaps = [g for g in data.get("gaps") or [] if isinstance(g, dict) and g.get("id") == unit_id]
    if not gaps:
        checked = any(isinstance(c, dict) and c.get("id") == unit_id for c in data.get("checked") or [])
        return "desk:checked" if checked else "desk:gone"
    if gaps[0].get("pr_open") or gaps[0].get("pr_numbers"):
        return "desk:pr_open"
    if gaps[0].get("reserved_bound") or (gaps[0].get("reserved") and gaps[0].get("offerable") is False):
        return "desk:reserved"
    return ""


_DESK_RAW: dict[str, Any] = {}
_DESK_DEAD: set[str] = set()


def fetch_unit_detail(unit_id: str, timeout_s: int = 15) -> dict[str, Any] | None:
    url = DEFAULT_DESK_ROW_URL.format(unit_id=unit_id)
    req = urllib.request.Request(url, headers={"User-Agent": "Zama/1.2"})
    try:
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        _DESK_RAW[unit_id] = data
        if isinstance(data, dict):
            gaps = data.get("gaps")
            if isinstance(gaps, list) and gaps and isinstance(gaps[0], dict):
                return gaps[0]
            if isinstance(data.get("gap"), dict):
                return data["gap"]
            return data
        return None
    except Exception:
        return None


_PR_CACHE_LOCK = threading.Lock()
_PR_CACHE_TS = 0.0
_PR_CACHE_UNITS: set[str] = set()
DEFAULT_DESK_ROW_URL = "https://pequalnp.com/desk/row?gap={unit_id}"
RACE_REASONS = frozenset({"at_cap", "paused_dead", "resting_after_expiry"})


def _is_row_actionable(row: dict[str, Any]) -> bool:
    """Shipping famfeed.py parity: skip units with open/attached PRs or non-raceable unofferable status."""
    if row.get("pr_open") or row.get("pr_numbers"):
        return False
    if "offerable" in row and row.get("offerable") is False:
        return str(row.get("reason") or "") in RACE_REASONS
    return True


def _extract_value_k_from_lean(lean_path: Path, row: dict[str, Any] | None = None) -> int | None:
    """Recover value_k for value-kind units from row or theorem signature on retry."""
    if isinstance(row, dict) and str(row.get("kind") or "") != "value":
        return None
    try:
        head = lean_path.read_text(encoding="utf-8", errors="replace")[:4000]
    except OSError:
        return None
    m = re.search(r"theorem\s+\S+[\s\S]{0,600}?=\s*(\d+)\b", head)
    if m:
        return int(m.group(1))
    m2 = re.search(r"HasCircuitSize\w*\s+\S+\s+(\d+)\b", head)
    if m2:
        return int(m2.group(1))
    return None


def _start_claimed_bg_updater(
    runs_dir: Path,
    upstream_repo: str = DEFAULT_UPSTREAM_GH,
    *,
    handle: str = "",
    interval_s: float = 30.0,
) -> tuple[threading.Event, callable]:
    """Non-blocking background PR scanner (Shipping claimed.py parity).

    Updates the in-memory claimed set AND writes `runs/claimed.txt` (`<unit_id> <utc_epoch>`)
    for rival PRs so the live TUI gaprace panel has exact rival timestamps without stalling the poll loop.
    """
    stop_ev = threading.Event()
    lock = threading.Lock()
    state: dict[str, set[str]] = {"claimed": set()}
    claimed_txt = runs_dir / "claimed.txt"

    def _refresh_once() -> None:
        try:
            proc = subprocess.run(
                [
                    "gh", "pr", "list", "-R", upstream_repo,
                    "--state", "all", "--limit", "400",
                    "--json", "title,state,createdAt,author",
                ],
                capture_output=True,
                text=True,
                timeout=15,
            )
            if proc.returncode != 0 or not proc.stdout.strip():
                return
            prs = json.loads(proc.stdout)
            claimed: set[str] = set()
            rival_lines: list[str] = []
            from datetime import datetime
            for pr in prs:
                st = str(pr.get("state", "")).upper()
                if st == "CLOSED":
                    continue
                title = str(pr.get("title", ""))
                author = str((pr.get("author") or {}).get("login") or "")
                created = str(pr.get("createdAt") or "")
                ep = 0
                if created:
                    try:
                        ep = int(datetime.fromisoformat(created.replace("Z", "+00:00")).timestamp())
                    except Exception:
                        ep = 0
                for uid in re.findall(r"\bL-[a-z]+-\d+\b", title):
                    claimed.add(uid)
                    if ep > 0 and (not handle or author.lower() != handle.lower()):
                        rival_lines.append(f"{uid} {ep}")
            rest_open = fetch_open_pr_units_rest(
                upstream_repo=upstream_repo,
                max_pages=5,
                timeout_s=15,
                run_fn=subprocess.run,
            )
            claimed |= rest_open
            with lock:
                state["claimed"] = claimed
            with _PR_CACHE_LOCK:
                global _PR_CACHE_TS, _PR_CACHE_UNITS
                _PR_CACHE_UNITS = set(claimed)
                _PR_CACHE_TS = time.monotonic()
            if rival_lines:
                try:
                    runs_dir.mkdir(parents=True, exist_ok=True)
                    tmp = claimed_txt.with_suffix(".tmp")
                    tmp.write_text("\n".join(rival_lines) + "\n", encoding="utf-8")
                    os.replace(tmp, claimed_txt)
                except OSError:
                    pass
        except Exception:
            pass

    def _loop() -> None:
        while not stop_ev.is_set():
            _refresh_once()
            stop_ev.wait(interval_s)

    threading.Thread(target=_loop, name="claimed-bg", daemon=True).start()

    def _get() -> set[str]:
        with lock:
            return set(state["claimed"])

    return stop_ev, _get


def fetch_claimed_units(upstream_repo: str = DEFAULT_UPSTREAM_GH, timeout_s: int = 15) -> set[str]:
    """Return unit IDs seen in the recent GitHub open-PR window or recent PR list (pre-filter only)."""
    claimed = fetch_open_pr_units_rest(
        upstream_repo=upstream_repo,
        max_pages=5,
        timeout_s=timeout_s,
        run_fn=subprocess.run,
    )
    try:
        proc = subprocess.run(
            ["gh", "pr", "list", "-R", upstream_repo, "--state", "all", "--limit", "500", "--json", "title,state"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            prs = json.loads(proc.stdout)
            for pr in prs:
                if str(pr.get("state", "")).upper() == "CLOSED":
                    continue
                for m in re.findall(r"\bL-[a-z]+-\d+\b", str(pr.get("title", ""))):
                    claimed.add(m)
    except Exception:
        pass
    return claimed


def desk_row_has_pr(unit_id: str, timeout_s: int = 10) -> bool:
    """Return True if pequalnp.com/desk/row reports an open or attached PR for unit_id."""
    url = DEFAULT_DESK_ROW_URL.format(unit_id=unit_id)
    req = urllib.request.Request(url, headers={"User-Agent": "Zama/1.1"})
    try:
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        for g in data.get("gaps", []) if isinstance(data, dict) else []:
            if g.get("id") == unit_id:
                return bool(g.get("pr_open") or g.get("pr_numbers"))
        return False
    except Exception:
        return False


def fetch_claimed_units_cached(
    upstream_repo: str = DEFAULT_UPSTREAM_GH,
    *,
    ttl_s: float = 15.0,
    timeout_s: int = 15,
) -> set[str]:
    """Thread-safe TTL-cached set of unit IDs with open PRs (avoids redundant `gh` spawns)."""
    global _PR_CACHE_TS, _PR_CACHE_UNITS
    now = time.monotonic()
    with _PR_CACHE_LOCK:
        if now - _PR_CACHE_TS > ttl_s or _PR_CACHE_TS == 0.0:
            fresh = fetch_claimed_units(upstream_repo=upstream_repo, timeout_s=timeout_s)
            if fresh or _PR_CACHE_TS == 0.0:
                _PR_CACHE_UNITS = fresh
            _PR_CACHE_TS = time.monotonic()
        return set(_PR_CACHE_UNITS)


def has_existing_pr(
    unit_id: str,
    upstream_repo: str = DEFAULT_UPSTREAM_GH,
    *,
    ttl_s: float = 15.0,
    check_desk: bool = True,
) -> bool:
    """Strict zero-duplicate PR guard: True if ANY open/merged PR exists on GitHub OR desk."""
    if unit_id in fetch_claimed_units_cached(upstream_repo=upstream_repo, ttl_s=ttl_s):
        return True
    return desk_row_has_pr(unit_id) if check_desk else False


def _already_solved_units(ledger: Ledger, *, submit: bool = False) -> set[str]:
    statuses = "('submitted', 'pr_exists', 'staged')" if submit else "('verified', 'submitted', 'pr_exists', 'staged')"
    rows = ledger._conn.execute(
        f"SELECT DISTINCT unit_id FROM receipts WHERE status IN {statuses}"
    ).fetchall()
    return {str(r["unit_id"]) for r in rows}


def _is_backlog_hard(row: dict[str, Any], stage_hours: float, now: float | None = None) -> bool:
    """Return True if unit is a HARD backlog unit older than stage_hours (eligible for stealth local staging)."""
    if stage_hours <= 0:
        return False
    # Gatekeep HARD units and units nobody has touched (no holders, never held): both are
    # stealth-staged and released in one burst by `./zama flush` (watch triggers it by itself).
    untouched = not row.get("held") and not row.get("holders")
    if str(row.get("level") or "").lower() != "hard" and not untouched:
        return False
    posted = str(row.get("posted_at") or "").strip()
    if not posted:
        return False
    try:
        from datetime import datetime, timezone
        ts = datetime.fromisoformat(posted.replace("Z", "+00:00")).timestamp()
        cur = time.time() if now is None else now
        return (cur - ts) >= (stage_hours * 3600.0)
    except Exception:
        return False


def _failed_units_by_solver(ledger: Ledger, current_digests: dict[str, str]) -> dict[str, set[str]]:
    """Return {solver_name: {unit_id, ...}} for failures matching the current solver digest.

    Scoping by (solver, solver_digest) prevents idle thrash on unchanged solvers while
    automatically retrying failed units whenever a solver is updated or a new solver is added.
    """
    out: dict[str, set[str]] = {}
    rows = ledger._conn.execute(
        "SELECT unit_id, solver, solver_digest FROM units WHERE state IN ('FAILED_PERMANENT', 'FAILED_RETRYABLE')"
    ).fetchall()
    for r in rows:
        sname = str(r["solver"] or "")
        uid = str(r["unit_id"] or "")
        rec_dig = str(r["solver_digest"] or "")
        cur_dig = current_digests.get(sname, "")
        if sname and uid and (not rec_dig or not cur_dig or rec_dig == cur_dig):
            out.setdefault(sname, set()).add(uid)
    return out




class SolverRetryTracker:
    """Tracks solver-failed units and automatically re-queues them when a solver's files update on disk."""

    def __init__(self, solvers_dir: Path) -> None:
        self.solvers_dir = solvers_dir
        self._lock = threading.Lock()
        self._mtimes: dict[str, float] = {}
        self._failed: dict[str, set[str]] = {}

    def _solver_mtime(self, solver_name: str) -> float:
        d = self.solvers_dir / solver_name
        if not d.is_dir():
            return 0.0
        mt = 0.0
        for p in d.rglob("*"):
            if p.is_file() and p.suffix in {".py", ".c", ".cpp", ".json"}:
                try:
                    mt = max(mt, p.stat().st_mtime)
                except OSError:
                    pass
        return mt

    def record_failure(self, solver_name: str, unit_id: str) -> None:
        with self._lock:
            if solver_name not in self._mtimes:
                self._mtimes[solver_name] = self._solver_mtime(solver_name)
            self._failed.setdefault(solver_name, set()).add(unit_id)

    def pop_retryable_by_solver(self) -> dict[str, list[str]]:
        retry: dict[str, list[str]] = {}
        with self._lock:
            for sname, uids in list(self._failed.items()):
                if not uids:
                    continue
                cur = self._solver_mtime(sname)
                prev = self._mtimes.get(sname, cur)
                self._mtimes[sname] = cur
                if cur > prev:
                    retry[sname] = sorted(uids)
                    uids.clear()
        return retry

    def pop_retryable(self) -> list[str]:
        retry: list[str] = []
        for uids in self.pop_retryable_by_solver().values():
            retry.extend(uids)
        return retry


def run_race(
    cfg: Config,
    *,
    workers: int | None = None,
    lean_slots: int | None = None,
    submit_slots: int = 1,
    submit: bool = False,
    standalone_lean: bool = False,
    solve_ahead: bool = True,
    burst_claim: int = 0,
    once: bool = True,
    poll_s: float = 1.5,
    board_source: str | None = None,
    skip_claimed: bool = True,
    max_units: int = 0,
    heavy: bool = False,
    min_points: int | None = None,
) -> int:
    n_workers = max(1, workers or min(os.cpu_count() or 4, 8))
    n_lean = max(1, lean_slots or 1)
    n_submit = max(1, submit_slots)
    eff_min_points = (10000 if heavy else 0) if min_points is None else max(0, int(min_points))
    is_live_board = not (board_source and Path(board_source).is_file())
    try:
        stage_hours = float(os.environ.get("ZAMA_STAGE_HOURS", "0") or "0")
    except ValueError:
        stage_hours = 0.0
    fleet = parse_fleet_spec(cfg.fleet_spec, fallback_remote=cfg.remote_worker)

    registry = SolverRegistry(cfg.root / "solvers", auto_waves_path=cfg.runs_dir / "auto_waves.json")
    lean_sem = threading.Semaphore(n_lean)
    slot_raw = os.environ.get("ZAMA_SLOTS", "").strip()
    slot_paths = [Path(p.strip()).expanduser() for p in slot_raw.split(",") if p.strip()] if slot_raw else []
    slot_bridges: list[Any] = []
    for sp in slot_paths:
        b = UpstreamBridge(sp, handle=cfg.pnp_handle, model=cfg.pnp_model, lean_sem=lean_sem)
        if b.is_ready()[0]:
            slot_bridges.append(b)
    bridge = UpstreamBridge(cfg.pnp_repo, handle=cfg.pnp_handle, model=cfg.pnp_model, lean_sem=lean_sem)
    ok, msg = bridge.is_ready()
    if not ok:
        print(f"ERROR: {msg}")
        return 1
    if not slot_bridges:
        slot_bridges = [bridge]
    # Air / remote check+submit lanes (Shipping airship.py 1:1 parity): independent remote CPU/RAM
    air_slots_raw = os.environ.get("ZAMA_AIR_SLOTS", "").strip()
    remote_nodes = [n for n in fleet if not n.is_local]
    if air_slots_raw and remote_nodes and is_live_board:
        air_node = remote_nodes[0]
        for rpath in (p.strip() for p in air_slots_raw.split(",") if p.strip()):
            slot_bridges.append(RemoteSubmitBridge(air_node, rpath, handle=cfg.pnp_handle, model=cfg.pnp_model))
        n_submit = max(n_submit, len(slot_bridges))

    events = EventLog(cfg.runs_dir / "events.jsonl")
    ledger_lock = threading.Lock()
    ledger = Ledger(cfg.ledger_path)
    recov = ledger.recover_stale_units()
    if recov["submit_recovered"] or recov["active_recovered"]:
        print(f"[race] crash-recovery: {recov['submit_recovered']} pending submit(s), {recov['active_recovered']} stale active unit(s)", flush=True)
    retry_tracker = SolverRetryTracker(cfg.root / "solvers")
    fleet_health = FleetHealth()
    seen_board_ids: set[str] = set()
    in_flight_lock = threading.Lock()
    in_flight: set[str] = set()
    seq_gen = count()

    # Decoupled 3-stage queues: fast_q (fresh + fast solvers, never starved by HARD) +
    # solve_q (HARD backlog) -> lean_q (FastFirst: smallest .lean first) -> submit_q
    fast_q: queue.PriorityQueue[Any] = queue.PriorityQueue()
    solve_q: queue.PriorityQueue[Any] = queue.PriorityQueue()
    lean_q: queue.PriorityQueue[Any] = queue.PriorityQueue()
    submit_q: queue.Queue[Any] = queue.Queue()

    n_fast_workers = n_workers if (once or n_workers <= 2) else max(2, n_workers // 2)
    n_backlog_workers = 0 if (once or n_workers <= 2) else max(1, n_workers - n_fast_workers)
    claimed_stop_ev: threading.Event | None = None
    get_claimed_bg = None
    if skip_claimed and is_live_board and not once:
        claimed_stop_ev, get_claimed_bg = _start_claimed_bg_updater(cfg.runs_dir, handle=cfg.pnp_handle)

    def _finish_inflight(unit_id: str) -> None:
        with in_flight_lock:
            in_flight.discard(unit_id)

    def _print_rec(rec: Receipt) -> None:
        print(
            f"  {rec.unit_id:16s} | {rec.solver:10s} | {rec.status:12s} | "
            f"{rec.elapsed_s:6.2f}s | {rec.failure_reason[:80]}",
            flush=True,
        )

    def _solver_digest(spec_dir: Path) -> str:
        parts: list[str] = []
        for p in sorted(spec_dir.rglob("*")):
            if p.is_file() and p.suffix in {".py", ".c", ".cpp", ".json"}:
                try:
                    st = p.stat()
                    parts.append(f"{p.name}:{int(st.st_mtime)}:{st.st_size}")
                except OSError:
                    pass
        return hashlib.sha256("|".join(parts).encode("utf-8")).hexdigest()[:12]

    def _solve_worker(wid: int, src_q: queue.PriorityQueue[Any], prefix: str = "w") -> None:
        wname = f"{prefix}{wid}"
        while True:
            item = src_q.get()
            _prio, _seq, row = item
            if row is None:
                src_q.task_done()
                return
            unit_id = row_unit_id(row)
            handed_off = False
            try:
                matches = registry.match(row)
                if not matches:
                    continue

                full_row = row
                if "statement" not in row and "gaps" not in row and is_live_board:
                    hydrated = fetch_unit_detail(unit_id)
                    dead = desk_dead_reason(unit_id, _DESK_RAW.pop(unit_id, None))
                    if dead:
                        _DESK_DEAD.add(unit_id)
                        # Zero-cost pre-solve gate: the hydration call already told us the gap is taken.
                        with ledger_lock:
                            ledger.upsert_unit(unit_id, state="PR_EXISTS", worker=wname, detail=dead)
                        events.emit(worker=wname, unit_id=unit_id, solver="-", phase="gen", status="pr_exists", detail=dead)
                        continue
                    if hydrated:
                        full_row = {**row, **hydrated}

                stmt = row_statement_text(full_row)
                stmt_hash = sha256_text(stmt)
                run_dir = cfg.runs_dir / unit_id
                run_dir.mkdir(parents=True, exist_ok=True)
                row_path = run_dir / f"{unit_id}.row.json"
                row_path.write_text(json.dumps(full_row, indent=2, sort_keys=True), encoding="utf-8")

                target_node = fleet_health.select_healthy_node(fleet, unit_id)
                for spec in matches:
                    with ledger_lock:
                        if ledger.has_failed(stmt_hash, spec.name):
                            continue
                        ledger.upsert_unit(
                            unit_id,
                            state="SOLVING",
                            family=spec.family,
                            statement_sha256=stmt_hash,
                            solver=spec.name,
                            solver_digest=_solver_digest(spec.directory),
                            worker=f"{wname}@{target_node.name}",
                            inc_attempt=True,
                        )

                    events.emit(worker=f"{wname}@{target_node.name}", unit_id=unit_id, solver=spec.name, phase="gen", status="running")
                    sres = None
                    if not target_node.is_local:
                        sres = run_remote_solver(target_node, spec.name, row_path, run_dir, spec.timeout_s)
                        if sres is None:
                            fleet_health.mark_down(target_node)
                            with ledger_lock:
                                ledger.upsert_node(
                                    target_node.name,
                                    target_node.target,
                                    healthy=False,
                                    down_until=time.time() + fleet_health.cooldown_s,
                                    last_error="remote solver failed/timeout",
                                )
                        else:
                            with ledger_lock:
                                ledger.upsert_node(
                                    target_node.name,
                                    target_node.target,
                                    healthy=True,
                                    down_until=0.0,
                                    last_error="",
                                )
                    if sres is None:
                        sres = registry.run(spec, row_path, run_dir)
                    if not sres.ok or sres.lean_path is None:
                        retry_tracker.record_failure(spec.name, unit_id)
                        rec = Receipt(
                            unit_id=unit_id,
                            family=spec.family,
                            statement_sha256=stmt_hash,
                            solver=spec.name,
                            provider="deterministic",
                            status="solver_fail",
                            lean_rc=None,
                            elapsed_s=sres.elapsed_s,
                            failure_reason=sres.reason,
                        )
                        with ledger_lock:
                            ledger.record(rec)
                            ledger.upsert_unit(unit_id, state="FAILED_PERMANENT", solver=spec.name, worker=wname, detail=sres.reason)
                        events.emit(
                            worker=wname, unit_id=unit_id, solver=spec.name, phase="gen",
                            status="solver_fail", elapsed_s=sres.elapsed_s, detail=sres.reason,
                        )
                        _print_rec(rec)
                        continue

                    _k_match = re.search(r"\bk=(\d+)\b", sres.stdout or "")
                    value_k: int | None = int(_k_match.group(1)) if (_k_match and str(full_row.get("kind") or "") == "value") else None
                    lint = prelint_lean(
                        sres.lean_path,
                        template=str(full_row.get("template") or "") or None,
                        value_k=value_k,
                    )
                    proof_hash = sha256_file(sres.lean_path)
                    if not lint.ok:
                        reason = "; ".join(lint.errors[:3])
                        rec = Receipt(
                            unit_id=unit_id,
                            family=spec.family,
                            statement_sha256=stmt_hash,
                            solver=spec.name,
                            provider="deterministic",
                            status="lint_fail",
                            lean_rc=1,
                            elapsed_s=sres.elapsed_s,
                            proof_sha256=proof_hash,
                            failure_reason=reason,
                            metadata={"size_bytes": lint.size_bytes, "lean_path": str(sres.lean_path)},
                        )
                        with ledger_lock:
                            ledger.record(rec)
                            ledger.upsert_unit(unit_id, state="FAILED_PERMANENT", solver=spec.name, worker=wname, detail=reason)
                        events.emit(
                            worker=wname, unit_id=unit_id, solver=spec.name, phase="gen",
                            status="lint_fail", elapsed_s=sres.elapsed_s, detail=reason,
                        )
                        _print_rec(rec)
                        continue

                    # Hand off to FastFirst Lean queue (smallest proof first) without blocking solver slot
                    stage_this = bool(submit and not standalone_lean and _is_backlog_hard(full_row, stage_hours))
                    # Shipping trick: fire non-blocking async lease claim at proof-ready time (skip when staging stealth backlog!)
                    if submit and not standalone_lean and solve_ahead and is_live_board and not stage_this:
                        threading.Thread(
                            target=lambda u=unit_id: bridge.next_unit(proof_of=u),
                            daemon=True,
                        ).start()
                    with ledger_lock:
                        ledger.upsert_unit(
                            unit_id,
                            state="QUEUED_LEAN",
                            solver=spec.name,
                            lean_path=str(sres.lean_path),
                            worker=wname,
                            detail=f"{lint.size_bytes} B" + (" [stage]" if stage_this else ""),
                        )
                    events.emit(worker=wname, unit_id=unit_id, solver=spec.name, phase="queue", status="waiting", detail=f"{lint.size_bytes} B")
                    lean_q.put((lint.size_bytes, next(seq_gen), {
                        "unit_id": unit_id,
                        "family": spec.family,
                        "stmt_hash": stmt_hash,
                        "solver": spec.name,
                        "lean_path": sres.lean_path,
                        "proof_hash": proof_hash,
                        "size_bytes": lint.size_bytes,
                        "solve_elapsed_s": sres.elapsed_s,
                        "value_k": value_k,
                        "reserved": bool(full_row.get("reserved")),
                        "row": full_row,
                        "stage": stage_this,
                    }))
                    handed_off = True
                    break
            finally:
                if not handed_off:
                    _finish_inflight(unit_id)
                src_q.task_done()

    def _lean_worker(lid: int) -> None:
        wname = f"l{lid}"
        while True:
            item = lean_q.get()
            _size, _seq, job = item
            if job is None:
                lean_q.task_done()
                return
            unit_id = job["unit_id"]
            handed_off = False
            try:
                # Shipping parity: when submitting live via solve_ahead, skip duplicate standalone Lean check
                # because submit_ahead runs the authoritative `tools/pnp.sh check <id>` + `submit <id>` once.
                # For stealth-staged HARD backlog units, run standalone Lean now and hold in runs/staged/!
                if submit and not standalone_lean and solve_ahead and not job.get("stage"):
                    with ledger_lock:
                        ledger.upsert_unit(
                            unit_id,
                            state="VERIFIED_PENDING_SUBMIT",
                            solver=job["solver"],
                            lean_path=str(job["lean_path"]),
                            worker=wname,
                            detail=f"{job['size_bytes']} B",
                        )
                    job["total_elapsed_s"] = job["solve_elapsed_s"]
                    submit_q.put(job)
                    handed_off = True
                    continue

                with ledger_lock:
                    ledger.upsert_unit(unit_id, state="VERIFYING", solver=job["solver"], worker=wname, detail=f"{job['size_bytes']} B")
                events.emit(worker=wname, unit_id=unit_id, solver=job["solver"], phase="check", status="checking")
                use_standalone = standalone_lean or solve_ahead
                chk = (
                    bridge.check_standalone_lean(job["lean_path"])
                    if use_standalone
                    else bridge.check(unit_id, job["lean_path"])
                )
                total_elapsed = job["solve_elapsed_s"] + chk.elapsed_s
                if chk.rc != 0:
                    err = (chk.stderr.strip() or chk.stdout.strip() or f"rc={chk.rc}")[:400]
                    rec = Receipt(
                        unit_id=unit_id,
                        family=job["family"],
                        statement_sha256=job["stmt_hash"],
                        solver=job["solver"],
                        provider="deterministic",
                        status="lean_fail",
                        lean_rc=chk.rc,
                        elapsed_s=total_elapsed,
                        proof_sha256=job["proof_hash"],
                        failure_reason=err,
                        metadata={"size_bytes": job["size_bytes"], "lean_path": str(job["lean_path"])},
                    )
                    with ledger_lock:
                        ledger.record(rec)
                        ledger.upsert_unit(unit_id, state="FAILED_PERMANENT", solver=job["solver"], worker=wname, detail=err)
                    events.emit(worker=wname, unit_id=unit_id, solver=job["solver"], phase="check", status="lean_fail", elapsed_s=total_elapsed, detail=err)
                    _print_rec(rec)
                    continue

                if job.get("stage"):
                    import shutil as _shutil
                    sdir = cfg.runs_dir / "staged" / str(job["solver"]) / unit_id
                    sdir.mkdir(parents=True, exist_ok=True)
                    dst_lean = sdir / job["lean_path"].name
                    _shutil.copy2(job["lean_path"], dst_lean)
                    (sdir / "row.json").write_text(json.dumps(job.get("row") or {"id": unit_id}, indent=2), encoding="utf-8")
                    (sdir / "meta.json").write_text(json.dumps({
                        "unit_id": unit_id,
                        "family": job["family"],
                        "stmt_hash": job["stmt_hash"],
                        "solver": job["solver"],
                        "lean_name": dst_lean.name,
                        "proof_hash": job["proof_hash"],
                        "size_bytes": job["size_bytes"],
                        "value_k": job.get("value_k"),
                        "reserved": bool(job.get("reserved")),
                        "staged_at": time.time(),
                    }, indent=2) + "\n", encoding="utf-8")
                    rec = Receipt(
                        unit_id=unit_id,
                        family=job["family"],
                        statement_sha256=job["stmt_hash"],
                        solver=job["solver"],
                        provider="deterministic",
                        status="staged",
                        lean_rc=0,
                        elapsed_s=total_elapsed,
                        proof_sha256=job["proof_hash"],
                        metadata={"size_bytes": job["size_bytes"], "lean_path": str(dst_lean)},
                    )
                    with ledger_lock:
                        ledger.record(rec)
                        ledger.upsert_unit(unit_id, state="STAGED", solver=job["solver"], lean_path=str(dst_lean), worker=wname, detail=f"staged {job['size_bytes']} B")
                    events.emit(worker=wname, unit_id=unit_id, solver=job["solver"], phase="pr", status="staged", elapsed_s=total_elapsed, detail=f"staged {job['size_bytes']} B")
                    _print_rec(rec)
                elif submit and not standalone_lean:
                    with ledger_lock:
                        ledger.upsert_unit(
                            unit_id,
                            state="QUEUED_SUBMIT",
                            solver=job["solver"],
                            lean_path=str(job["lean_path"]),
                            worker=wname,
                            detail=f"{job['size_bytes']} B",
                        )
                    job["total_elapsed_s"] = total_elapsed
                    submit_q.put(job)
                    handed_off = True
                else:
                    rec = Receipt(
                        unit_id=unit_id,
                        family=job["family"],
                        statement_sha256=job["stmt_hash"],
                        solver=job["solver"],
                        provider="deterministic",
                        status="verified",
                        lean_rc=0,
                        elapsed_s=total_elapsed,
                        proof_sha256=job["proof_hash"],
                        metadata={"size_bytes": job["size_bytes"], "lean_path": str(job["lean_path"])},
                    )
                    with ledger_lock:
                        ledger.record(rec)
                        ledger.upsert_unit(unit_id, state="VERIFIED", solver=job["solver"], worker=wname, detail=f"{job['size_bytes']} B")
                    events.emit(worker=wname, unit_id=unit_id, solver=job["solver"], phase="pr", status="verified", elapsed_s=total_elapsed, detail=f"{job['size_bytes']} B")
                    _print_rec(rec)
            finally:
                if not handed_off:
                    _finish_inflight(unit_id)
                lean_q.task_done()

    def _submit_worker(sid: int) -> None:
        slot_bridge = slot_bridges[(sid - 1) % len(slot_bridges)]
        wname = f"s{sid}@{slot_bridge.label}" if isinstance(slot_bridge, RemoteSubmitBridge) else f"s{sid}"
        while True:
            job = submit_q.get()
            if job is None:
                submit_q.task_done()
                return
            unit_id = job["unit_id"]
            try:
                status = "verified"
                unit_state = "VERIFIED_PENDING_SUBMIT"
                next_retry = 0.0
                submit_detail = f"{job['size_bytes']} B"
                if skip_claimed and is_live_board and has_existing_pr(unit_id):
                    status = "pr_exists"
                    unit_state = "PR_EXISTS"
                    submit_detail = "dropped: PR already exists on GitHub/desk"
                    events.emit(worker=wname, unit_id=unit_id, solver=job["solver"], phase="submit", status="pr_exists", detail=submit_detail)
                else:
                    with ledger_lock:
                        ledger.upsert_unit(unit_id, state="SUBMITTING", solver=job["solver"], worker=wname, detail=submit_detail)
                    events.emit(worker=wname, unit_id=unit_id, solver=job["solver"], phase="submit", status="submitting")
                    sub = (
                        slot_bridge.submit_ahead(
                            unit_id,
                            job["lean_path"],
                            value_k=job.get("value_k"),
                            reserved=bool(job.get("reserved")),
                            row=job.get("row"),
                        )
                        if solve_ahead
                        else slot_bridge.submit(unit_id, job["lean_path"])
                    )
                    if sub.rc == 0:
                        status = "submitted"
                        unit_state = "SUBMITTED"
                        _pr_m = re.search(r"pull/(\d+)|#(\d+)", (sub.stdout or "") + "\n" + (sub.stderr or ""))
                        if _pr_m:
                            _pr_n = _pr_m.group(1) or _pr_m.group(2)
                            submit_detail = f"#{_pr_n} {submit_detail}"
                    else:
                        submit_detail = (sub.stderr.strip() or sub.stdout.strip() or f"submit rc={sub.rc}")[:160]
                        low_err = submit_detail.lower()
                        if any(tok in low_err for tok in ("refused:", "waits for review", "already proved", "already exists", "was just proved")):
                            status = "pr_exists"
                            unit_state = "PR_EXISTS"
                            next_retry = 0.0
                        elif any(tok in low_err for tok in ("build failed", "type mismatch", "unknown identifier", "lean timeout", "declaration uses 'sorry'", "no value chosen")):
                            status = "lean_fail"
                            unit_state = "FAILED_PERMANENT"
                            next_retry = 0.0
                        else:
                            status = "verified"
                            unit_state = "VERIFIED_PENDING_SUBMIT"
                            next_retry = time.time() + 20.0
                        events.emit(worker=wname, unit_id=unit_id, solver=job["solver"], phase="submit", status="submit_fail", elapsed_s=sub.elapsed_s, detail=submit_detail)

                rec = Receipt(
                    unit_id=unit_id,
                    family=job["family"],
                    statement_sha256=job["stmt_hash"],
                    solver=job["solver"],
                    provider="deterministic",
                    status=status,
                    lean_rc=0,
                    elapsed_s=job.get("total_elapsed_s", 0.0),
                    proof_sha256=job.get("proof_hash", ""),
                    metadata={"size_bytes": job["size_bytes"], "lean_path": str(job["lean_path"])},
                )
                with ledger_lock:
                    ledger.record(rec)
                    ledger.upsert_unit(
                        unit_id,
                        state=unit_state,
                        solver=job["solver"],
                        lean_path=str(job["lean_path"]),
                        worker=wname,
                        detail=submit_detail,
                        next_retry_at=next_retry,
                    )
                events.emit(worker=wname, unit_id=unit_id, solver=job["solver"], phase="pr", status=status, elapsed_s=rec.elapsed_s, detail=submit_detail)
                _print_rec(rec)
            finally:
                _finish_inflight(unit_id)
                submit_q.task_done()

    threads: list[threading.Thread] = []
    for i in range(1, n_fast_workers + 1):
        t = threading.Thread(target=_solve_worker, args=(i, fast_q, "f"), name=f"fast-{i}", daemon=True)
        t.start()
        threads.append(t)
    for i in range(1, n_backlog_workers + 1):
        t = threading.Thread(target=_solve_worker, args=(i, solve_q, "w"), name=f"solve-{i}", daemon=True)
        t.start()
        threads.append(t)
    for i in range(1, n_lean + 1):
        t = threading.Thread(target=_lean_worker, args=(i,), name=f"lean-{i}", daemon=True)
        t.start()
        threads.append(t)
    for i in range(1, n_submit + 1):
        t = threading.Thread(target=_submit_worker, args=(i,), name=f"submit-{i}", daemon=True)
        t.start()
        threads.append(t)

    try:
        while True:
            if (cfg.runs_dir / "SLEEPING").exists():
                write_runtime_status(
                    cfg,
                    state="SLEEPING",
                    reason="Paused by user in sleep mode (press s to wake)",
                    inflight=len(in_flight),
                    submit_mode=bool(submit and not standalone_lean),
                )
                print("[race] stealth mode ON (runs/SLEEPING) — pausing solve/submit")
                if once:
                    return 0
                time.sleep(poll_s)
                continue

            prev_solver_names = {s.name for s in registry.solvers}
            registry.reload()
            if {s.name for s in registry.solvers} - prev_solver_names:
                registry.build_missing()
            retry_by_solver = retry_tracker.pop_retryable_by_solver()
            if retry_by_solver:
                with ledger_lock:
                    for sname, uids in retry_by_solver.items():
                        ledger.clear_failures(sname, uids)

            # Re-enqueue verified proofs whose submit failed transiently (skip solve + Lean!)
            if submit and not standalone_lean:
                with ledger_lock:
                    pending_subs = ledger.pending_submit_units()
                for urow in pending_subs:
                    uid = str(urow["unit_id"])
                    lp = Path(str(urow["lean_path"]))
                    if not lp.is_file():
                        continue
                    saved_row: dict[str, Any] = {}
                    rp = cfg.runs_dir / uid / f"{uid}.row.json"
                    if rp.is_file():
                        try:
                            saved_row = json.loads(rp.read_text(encoding="utf-8"))
                        except Exception:
                            saved_row = {}
                    vk = _extract_value_k_from_lean(lp, saved_row or None)
                    with in_flight_lock:
                        if uid in in_flight:
                            continue
                        in_flight.add(uid)
                    submit_q.put({
                        "unit_id": uid,
                        "family": str(urow.get("family") or ""),
                        "stmt_hash": str(urow.get("statement_sha256") or ""),
                        "solver": str(urow.get("solver") or ""),
                        "lean_path": lp,
                        "proof_hash": sha256_file(lp),
                        "size_bytes": lp.stat().st_size,
                        "total_elapsed_s": 0.0,
                        "value_k": vk,
                        "reserved": bool(saved_row.get("reserved")),
                        "row": saved_row or {"id": uid},
                    })

            board_err: str | None = None
            try:
                board = fetch_board(board_source, cache_path=cfg.runs_dir / "board_cache.json")
            except Exception as e:
                board = []
                board_err = str(e)[:120]

            if skip_claimed and is_live_board and not board_err:
                claimed = get_claimed_bg() if get_claimed_bg is not None else fetch_claimed_units_cached()
            else:
                claimed = set()
            solver_digests = {s.name: _solver_digest(s.directory) for s in registry.solvers}
            with ledger_lock:
                done_ids = _already_solved_units(ledger, submit=(submit and not standalone_lean))
                failed_by_solver = _failed_units_by_solver(ledger, solver_digests)

            candidates: list[tuple[dict[str, Any], list[Any]]] = []
            fresh_ids: list[str] = []
            matched_open = 0
            claimed_or_pr_count = 0
            already_solved_count = 0
            uncovered_count = 0
            for row in board:
                if eff_min_points > 0 and int(row.get("points") or row.get("weight") or 0) < eff_min_points:
                    continue
                uid = row_unit_id(row)
                matches = registry.match(row)
                has_solver = bool(matches)
                if has_solver:
                    matched_open += 1
                else:
                    uncovered_count += 1
                if uid in done_ids:
                    already_solved_count += 1
                    continue
                if has_solver and all(uid in failed_by_solver.get(sp.name, set()) for sp in matches):
                    already_solved_count += 1
                    continue
                if uid in claimed or uid in _DESK_DEAD or not _is_row_actionable(row):
                    claimed_or_pr_count += 1
                    continue
                with in_flight_lock:
                    if uid in in_flight:
                        continue
                if has_solver:
                    candidates.append((row, matches))
                    if seen_board_ids and uid not in seen_board_ids:
                        fresh_ids.append(uid)

            seen_board_ids.update(row_unit_id(r) for r in board)

            fresh_set = set(fresh_ids)
            if heavy:
                candidates.sort(key=lambda pair: (
                    -int(pair[0].get("points") or pair[0].get("weight") or 0),
                    0 if pair[0].get("offerable", True) else 1,
                    min((sp.priority for sp in pair[1]), default=100),
                ))
            else:
                candidates.sort(key=lambda pair: (
                    0 if row_unit_id(pair[0]) in fresh_set else 1,
                    0 if pair[0].get("offerable", True) else 1,
                    min((sp.priority for sp in pair[1]), default=100),
                    int(pair[0].get("value_max") or pair[0].get("vmax") or 999),
                    -int(pair[0].get("points") or pair[0].get("weight") or 0),
                ))

            if max_units > 0:
                selected_rows = [r for r, _ in candidates[:max_units]]
            elif heavy and not once:
                room = max(0, max(n_workers * 3, 12) - fast_q.qsize())
                selected_rows = [r for r, _ in candidates[:room]]
            elif not once:
                # Backpressure + fair multi-family round-robin (Shipping parity):
                # fresh units always go first; remaining backlog interleaves families so
                # 300 hard foud6 units never starve fast families (value6, sixub, hull, onerow, etc.).
                room = max(0, max(n_workers * 3, 12) - solve_q.qsize())
                fresh_rows = [r for r, _ in candidates if row_unit_id(r) in fresh_set]
                by_fam: dict[str, list[dict[str, Any]]] = {}
                for r, ms in candidates:
                    if row_unit_id(r) in fresh_set:
                        continue
                    fam_key = ms[0].name if ms else "other"
                    by_fam.setdefault(fam_key, []).append(r)
                other_rows: list[dict[str, Any]] = []
                fam_keys = list(by_fam.keys())
                while len(other_rows) < room and fam_keys:
                    next_keys: list[str] = []
                    for fk in fam_keys:
                        if len(other_rows) >= room:
                            break
                        bucket = by_fam[fk]
                        if bucket:
                            other_rows.append(bucket.pop(0))
                        if bucket:
                            next_keys.append(fk)
                    fam_keys = next_keys
                selected_rows = fresh_rows + other_rows
            else:
                selected_rows = [r for r, _ in candidates]

            enqueued = 0
            for idx, row in enumerate(selected_rows):
                uid = row_unit_id(row)
                with in_flight_lock:
                    if uid in in_flight:
                        continue
                    in_flight.add(uid)
                is_fast = True if heavy else ((n_backlog_workers == 0) or (uid in fresh_set) or (not _is_backlog_hard(row, stage_hours)))
                target_q = fast_q if is_fast else solve_q
                prio = (0 if heavy or uid in fresh_set else 1) * 10000 + idx
                target_q.put((prio, next(seq_gen), row))
                enqueued += 1

            st_code, st_reason = build_poll_reason(
                board_open=len(board),
                board_error=board_err,
                enqueued=enqueued,
                inflight=len(in_flight),
                matched_open=matched_open,
                claimed_or_pr=claimed_or_pr_count,
                already_solved=already_solved_count,
                uncovered=uncovered_count,
                submit_mode=bool(submit and not standalone_lean),
            )
            write_runtime_status(
                cfg,
                state=st_code,
                reason=st_reason,
                board_open=len(board),
                board_matched=matched_open,
                board_claimed_or_pr=claimed_or_pr_count,
                board_already_solved=already_solved_count,
                board_uncovered=uncovered_count,
                inflight=len(in_flight),
                submit_mode=bool(submit and not standalone_lean),
            )

            print(
                f"[race] board={len(board)} claimed_skip={len(claimed)} enqueued={enqueued} "
                f"inflight={len(in_flight)} fresh={len(fresh_ids)} workers={n_workers} lean={n_lean} submit={n_submit} fleet={len(fleet)}",
                flush=True,
            )

            if once:
                fast_q.join()
                solve_q.join()
                lean_q.join()
                submit_q.join()
                return 0
            time.sleep(poll_s)
    finally:
        if claimed_stop_ev is not None:
            claimed_stop_ev.set()
        for _ in range(n_fast_workers):
            fast_q.put((10**12, next(seq_gen), None))
        for _ in range(n_backlog_workers):
            solve_q.put((10**12, next(seq_gen), None))
        for _ in range(n_lean):
            lean_q.put((10**12, next(seq_gen), None))
        for _ in range(n_submit):
            submit_q.put(None)
        for t in threads:
            t.join(timeout=2.0)
        ledger.close()
