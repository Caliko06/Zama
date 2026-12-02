"""Parallel race engine (board scanner + claimed PR filter + concurrent solver/Lean pool)."""
from __future__ import annotations

import json
import os
import re
import subprocess
import threading
import time
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

from .config import Config
from .fleet import FleetHealth, parse_fleet_spec, run_remote_solver, select_node
from .ledger import Ledger, Receipt, sha256_file, sha256_text
from .registry import SolverRegistry, row_statement_text, row_unit_id
from .upstream import UpstreamBridge, prelint_lean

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


def fetch_board(board_source: str | None = None, timeout_s: int = 20) -> list[dict[str, Any]]:
    """Load open units from a local JSON file or pequalnp.com/desk/board."""
    if board_source and Path(board_source).is_file():
        data = json.loads(Path(board_source).read_text(encoding="utf-8"))
    else:
        url = board_source or DEFAULT_BOARD_URL
        req = urllib.request.Request(url, headers={"User-Agent": "Zama/0.2"})
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            data = json.loads(resp.read().decode("utf-8"))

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


def fetch_unit_detail(unit_id: str, timeout_s: int = 15) -> dict[str, Any] | None:
    url = DEFAULT_UNIT_URL.format(unit_id=unit_id)
    req = urllib.request.Request(url, headers={"User-Agent": "Zama/0.2"})
    try:
        with urllib.request.urlopen(req, timeout=timeout_s) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        return data if isinstance(data, dict) else None
    except Exception:
        return None


_PR_CACHE_LOCK = threading.Lock()
_PR_CACHE_TS = 0.0
_PR_CACHE_UNITS: set[str] = set()
DEFAULT_DESK_ROW_URL = "https://pequalnp.com/desk/row?gap={unit_id}"


def fetch_claimed_units(upstream_repo: str = DEFAULT_UPSTREAM_GH, timeout_s: int = 15) -> set[str]:
    """Return unit IDs that already have an OPEN or MERGED PR on the upstream proofs repo."""
    try:
        proc = subprocess.run(
            ["gh", "pr", "list", "-R", upstream_repo, "--state", "open", "--limit", "500", "--json", "title,state"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        if proc.returncode != 0:
            return set()
        prs = json.loads(proc.stdout)
        claimed: set[str] = set()
        for pr in prs:
            if str(pr.get("state", "")).upper() == "CLOSED":
                continue
            for m in re.findall(r"\bL-[a-z]+-\d+\b", str(pr.get("title", ""))):
                claimed.add(m)
        return claimed
    except Exception:
        return set()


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


def has_existing_pr(
    unit_id: str,
    upstream_repo: str = DEFAULT_UPSTREAM_GH,
    *,
    ttl_s: float = 4.0,
    check_desk: bool = True,
) -> bool:
    """Strict zero-duplicate PR guard: True if ANY open/merged PR exists on GitHub OR desk."""
    global _PR_CACHE_TS, _PR_CACHE_UNITS
    now = time.monotonic()
    with _PR_CACHE_LOCK:
        if now - _PR_CACHE_TS > ttl_s:
            fresh = fetch_claimed_units(upstream_repo=upstream_repo, timeout_s=15)
            if fresh or _PR_CACHE_TS == 0.0:
                _PR_CACHE_UNITS = fresh
            _PR_CACHE_TS = time.monotonic()
        if unit_id in _PR_CACHE_UNITS:
            return True
    return desk_row_has_pr(unit_id) if check_desk else False


def _already_solved_units(ledger: Ledger, *, submit: bool = False) -> set[str]:
    statuses = "('submitted', 'pr_exists')" if submit else "('verified', 'submitted', 'pr_exists')"
    rows = ledger._conn.execute(
        f"SELECT DISTINCT unit_id FROM receipts WHERE status IN {statuses}"
    ).fetchall()
    return {str(r["unit_id"]) for r in rows}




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
    poll_s: int = 5,
    board_source: str | None = None,
    skip_claimed: bool = True,
    max_units: int = 0,
) -> int:
    n_workers = max(1, workers or min(os.cpu_count() or 4, 8))
    n_lean = max(1, lean_slots or min(n_workers, 4))
    n_submit = max(1, submit_slots)
    fleet = parse_fleet_spec(cfg.fleet_spec, fallback_remote=cfg.remote_worker)

    registry = SolverRegistry(cfg.root / "solvers", auto_waves_path=cfg.runs_dir / "auto_waves.json")
    bridge = UpstreamBridge(cfg.pnp_repo, handle=cfg.pnp_handle, model=cfg.pnp_model)
    ok, msg = bridge.is_ready()
    if not ok:
        print(f"ERROR: {msg}")
        return 1

    events = EventLog(cfg.runs_dir / "events.jsonl")
    lean_sem = threading.Semaphore(n_lean)
    submit_sem = threading.Semaphore(n_submit)
    ledger_lock = threading.Lock()
    ledger = Ledger(cfg.ledger_path)
    retry_tracker = SolverRetryTracker(cfg.root / "solvers")
    fleet_health = FleetHealth()
    seen_board_ids: set[str] = set()

    def handle_one(idx: int, row: dict[str, Any]) -> Receipt:
        wname = f"w{(idx % n_workers) + 1}"
        unit_id = row_unit_id(row)
        matches = registry.match(row)
        if not matches:
            return Receipt(unit_id, "unmatched", sha256_text(row_statement_text(row)), "none", "none", "no_solver", None, 0.0)

        # Hydrate full statement from desk if board only returned title/metadata
        full_row = row
        if "statement" not in row and "gaps" not in row and not (board_source and Path(board_source).is_file()):
            hydrated = fetch_unit_detail(unit_id)
            if hydrated:
                full_row = hydrated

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

            events.emit(worker=f"{wname}@{target_node.name}", unit_id=unit_id, solver=spec.name, phase="gen", status="running")
            sres = None
            if not target_node.is_local:
                sres = run_remote_solver(target_node, spec.name, row_path, run_dir, spec.timeout_s)
                if sres is None:
                    fleet_health.mark_down(target_node)
            if sres is None or not sres.ok:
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
                events.emit(
                    worker=wname, unit_id=unit_id, solver=spec.name, phase="gen",
                    status="solver_fail", elapsed_s=sres.elapsed_s, detail=sres.reason,
                )
                continue

            lint = prelint_lean(sres.lean_path)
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
                events.emit(
                    worker=wname, unit_id=unit_id, solver=spec.name, phase="gen",
                    status="lint_fail", elapsed_s=sres.elapsed_s, detail=reason,
                )
                continue

            events.emit(worker=wname, unit_id=unit_id, solver=spec.name, phase="queue", status="waiting")
            with lean_sem:
                events.emit(worker=wname, unit_id=unit_id, solver=spec.name, phase="check", status="checking")
                use_standalone = standalone_lean or solve_ahead
                chk = (
                    bridge.check_standalone_lean(sres.lean_path)
                    if use_standalone
                    else bridge.check(unit_id, sres.lean_path)
                )

            if chk.rc != 0:
                err = (chk.stderr.strip() or chk.stdout.strip() or f"rc={chk.rc}")[:400]
                rec = Receipt(
                    unit_id=unit_id,
                    family=spec.family,
                    statement_sha256=stmt_hash,
                    solver=spec.name,
                    provider="deterministic",
                    status="lean_fail",
                    lean_rc=chk.rc,
                    elapsed_s=sres.elapsed_s + chk.elapsed_s,
                    proof_sha256=proof_hash,
                    failure_reason=err,
                    metadata={"size_bytes": lint.size_bytes, "lean_path": str(sres.lean_path)},
                )
                with ledger_lock:
                    ledger.record(rec)
                events.emit(
                    worker=wname, unit_id=unit_id, solver=spec.name, phase="check",
                    status="lean_fail", elapsed_s=rec.elapsed_s, detail=err,
                )
                continue

            status = "verified"
            submit_detail = f"{lint.size_bytes} B"
            if submit and not standalone_lean:
                is_live_board = not (board_source and Path(board_source).is_file())
                if skip_claimed and is_live_board and has_existing_pr(unit_id):
                    status = "pr_exists"
                    submit_detail = "dropped: PR already exists on GitHub/desk"
                    events.emit(
                        worker=wname, unit_id=unit_id, solver=spec.name, phase="submit",
                        status="pr_exists", detail=submit_detail,
                    )
                else:
                    events.emit(worker=wname, unit_id=unit_id, solver=spec.name, phase="submit", status="submitting")
                    with submit_sem:
                        sub = (
                            bridge.submit_ahead(unit_id, sres.lean_path)
                            if solve_ahead
                            else bridge.submit(unit_id, sres.lean_path)
                        )
                    if sub.rc == 0:
                        status = "submitted"
                    else:
                        status = "verified"
                        submit_detail = (sub.stderr.strip() or sub.stdout.strip() or f"submit rc={sub.rc}")[:160]
                        events.emit(
                            worker=wname, unit_id=unit_id, solver=spec.name, phase="submit",
                            status="submit_fail", elapsed_s=sub.elapsed_s, detail=submit_detail,
                        )

            rec = Receipt(
                unit_id=unit_id,
                family=spec.family,
                statement_sha256=stmt_hash,
                solver=spec.name,
                provider="deterministic",
                status=status,
                lean_rc=0,
                elapsed_s=sres.elapsed_s + chk.elapsed_s,
                proof_sha256=proof_hash,
                metadata={"size_bytes": lint.size_bytes, "lean_path": str(sres.lean_path)},
            )
            with ledger_lock:
                ledger.record(rec)
            events.emit(
                worker=wname, unit_id=unit_id, solver=spec.name, phase="pr",
                status=status, elapsed_s=rec.elapsed_s, detail=submit_detail,
            )
            return rec

        return Receipt(unit_id, "unmatched", stmt_hash, "none", "none", "no_solver", None, 0.0)

    try:
        while True:
            if (cfg.runs_dir / "SLEEPING").exists():
                print("[race] stealth mode ON (runs/SLEEPING) — pausing solve/submit")
                if once:
                    return 0
                time.sleep(poll_s)
                continue

            registry.reload()
            retry_by_solver = retry_tracker.pop_retryable_by_solver()
            if retry_by_solver:
                with ledger_lock:
                    for sname, uids in retry_by_solver.items():
                        ledger.clear_failures(sname, uids)
            board = fetch_board(board_source)
            claimed = fetch_claimed_units() if (skip_claimed and not (board_source and Path(board_source).is_file())) else set()
            with ledger_lock:
                done_ids = _already_solved_units(ledger, submit=(submit and not standalone_lean))

            candidates = []
            fresh_ids: list[str] = []
            for row in board:
                uid = row_unit_id(row)
                if uid in done_ids or uid in claimed:
                    continue
                if registry.match(row):
                    candidates.append(row)
                    if seen_board_ids and uid not in seen_board_ids:
                        fresh_ids.append(uid)

            seen_board_ids.update(row_unit_id(r) for r in board)

            # Prioritize freshly dropped units and lowest value_max (easiest first)
            fresh_set = set(fresh_ids)
            candidates.sort(key=lambda r: (0 if row_unit_id(r) in fresh_set else 1, -int(r.get("points") or r.get("weight") or 0), int(r.get("value_max") or r.get("vmax") or 999)))

            if burst_claim > 0 and submit and fresh_ids and not standalone_lean:
                for uid in fresh_ids[:burst_claim]:
                    bridge.next_unit(unit_id=uid)
                    events.emit(worker="bst", unit_id=uid, solver="burst", phase="queue", status="claimed", detail="0s wave burst-claim")

            if max_units > 0:
                candidates = candidates[:max_units]

            print(
                f"[race] board={len(board)} claimed_skip={len(claimed)} matched={len(candidates)} "
                f"fresh={len(fresh_ids)} workers={n_workers} lean={n_lean} submit={n_submit} fleet={len(fleet)}"
            )
            if candidates:
                with ThreadPoolExecutor(max_workers=n_workers) as pool:
                    futs = [pool.submit(handle_one, i, row) for i, row in enumerate(candidates)]
                    for fut in as_completed(futs):
                        rec = fut.result()
                        print(f"  {rec.unit_id:16s} | {rec.solver:10s} | {rec.status:12s} | {rec.elapsed_s:6.2f}s | {rec.failure_reason[:80]}")

            if once:
                return 0
            time.sleep(poll_s)
    finally:
        ledger.close()
