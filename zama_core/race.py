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


def fetch_claimed_units(upstream_repo: str = DEFAULT_UPSTREAM_GH, timeout_s: int = 15) -> set[str]:
    """Return unit IDs that already have an open PR on the upstream proofs repo."""
    try:
        proc = subprocess.run(
            ["gh", "pr", "list", "-R", upstream_repo, "--state", "open", "--limit", "200", "--json", "title"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        if proc.returncode != 0:
            return set()
        prs = json.loads(proc.stdout)
        claimed: set[str] = set()
        for pr in prs:
            for m in re.findall(r"\bL-[a-zA-Z0-9_-]+\b", str(pr.get("title", ""))):
                claimed.add(m)
        return claimed
    except Exception:
        return set()


def _already_solved_units(ledger: Ledger) -> set[str]:
    rows = ledger._conn.execute(
        "SELECT DISTINCT unit_id FROM receipts WHERE status IN ('verified', 'submitted')"
    ).fetchall()
    return {str(r["unit_id"]) for r in rows}


def _run_remote_solver(
    remote_host: str,
    solver_name: str,
    row_path: Path,
    out_dir: Path,
    timeout_s: int,
):
    """Best-effort offload of a solver invocation over SSH when ZAMA_REMOTE_WORKER is configured."""
    from .registry import SolveResult

    remote_tmp = f"/tmp/zama_{row_path.stem}"
    t0 = time.monotonic()
    try:
        subprocess.run(["ssh", "-o", "ConnectTimeout=5", remote_host, f"mkdir -p {remote_tmp}"], check=True, capture_output=True, timeout=15)
        subprocess.run(["scp", "-q", str(row_path), f"{remote_host}:{remote_tmp}/row.json"], check=True, capture_output=True, timeout=15)
        proc = subprocess.run(
            ["ssh", "-o", "ConnectTimeout=5", remote_host,
             f"cd ~/Zama/solvers/{solver_name} && python3 solve.py {remote_tmp}/row.json {remote_tmp}"],
            capture_output=True, text=True, timeout=timeout_s,
        )
        elapsed = time.monotonic() - t0
        if proc.returncode != 0:
            return None
        m = re.search(r"^OK\s+(\S+)", proc.stdout, re.MULTILINE)
        if not m:
            return None
        rpath = m.group(1)
        local_dst = out_dir / Path(rpath).name
        subprocess.run(["scp", "-q", f"{remote_host}:{rpath}", str(local_dst)], check=True, capture_output=True, timeout=20)
        return SolveResult(True, solver_name, local_dst, elapsed, proc.stdout, proc.stderr)
    except Exception:
        return None


def run_race(
    cfg: Config,
    *,
    workers: int | None = None,
    lean_slots: int | None = None,
    submit_slots: int = 1,
    submit: bool = False,
    standalone_lean: bool = False,
    once: bool = True,
    poll_s: int = 5,
    board_source: str | None = None,
    skip_claimed: bool = True,
    max_units: int = 0,
) -> int:
    n_workers = max(1, workers or min(os.cpu_count() or 4, 8))
    n_lean = max(1, lean_slots or min(n_workers, 4))
    n_submit = max(1, submit_slots)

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

        for spec in matches:
            with ledger_lock:
                if ledger.has_failed(stmt_hash, spec.name):
                    continue

            events.emit(worker=wname, unit_id=unit_id, solver=spec.name, phase="solve", status="running")
            sres = None
            # Optional remote SSH worker offload (odd units when ZAMA_REMOTE_WORKER is set)
            if cfg.remote_worker and (idx % 2 == 1):
                sres = _run_remote_solver(cfg.remote_worker, spec.name, row_path, run_dir, spec.timeout_s)
            if sres is None or not sres.ok:
                sres = registry.run(spec, row_path, run_dir)
            if not sres.ok or sres.lean_path is None:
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
                    worker=wname, unit_id=unit_id, solver=spec.name, phase="solve",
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
                    worker=wname, unit_id=unit_id, solver=spec.name, phase="lint",
                    status="lint_fail", elapsed_s=sres.elapsed_s, detail=reason,
                )
                continue

            events.emit(worker=wname, unit_id=unit_id, solver=spec.name, phase="lean", status="checking")
            with lean_sem:
                chk = (
                    bridge.check_standalone_lean(sres.lean_path)
                    if standalone_lean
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
                    worker=wname, unit_id=unit_id, solver=spec.name, phase="lean",
                    status="lean_fail", elapsed_s=rec.elapsed_s, detail=err,
                )
                continue

            status = "verified"
            submit_detail = f"{lint.size_bytes} B"
            if submit and not standalone_lean:
                events.emit(worker=wname, unit_id=unit_id, solver=spec.name, phase="submit", status="running")
                with submit_sem:
                    sub = bridge.submit(unit_id, sres.lean_path)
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
                worker=wname, unit_id=unit_id, solver=spec.name, phase="done",
                status=status, elapsed_s=rec.elapsed_s, detail=submit_detail,
            )
            return rec

        return Receipt(unit_id, "unmatched", stmt_hash, "none", "none", "no_solver", None, 0.0)

    try:
        while True:
            registry.reload()
            board = fetch_board(board_source)
            claimed = fetch_claimed_units() if (skip_claimed and not (board_source and Path(board_source).is_file())) else set()
            with ledger_lock:
                done_ids = _already_solved_units(ledger)

            candidates = []
            for row in board:
                uid = row_unit_id(row)
                if uid in done_ids or uid in claimed:
                    continue
                if registry.match(row):
                    candidates.append(row)

            if max_units > 0:
                candidates = candidates[:max_units]

            print(f"[race] board={len(board)} claimed_skip={len(claimed)} matched={len(candidates)} workers={n_workers} lean_slots={n_lean}")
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
