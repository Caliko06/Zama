"""Hybrid local-first runner: deterministic solvers -> pre-lint -> Lean check -> ledger."""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any

from .agents import dispatch_agent
from .config import Config
from .ledger import Ledger, Receipt, sha256_file, sha256_text
from .registry import SolverRegistry, row_statement_text, row_unit_id
from .upstream import UpstreamBridge, prelint_lean


def process_row(
    cfg: Config,
    registry: SolverRegistry,
    bridge: UpstreamBridge,
    ledger: Ledger,
    row: dict[str, Any],
    *,
    submit: bool = False,
    standalone_lean: bool = False,
) -> Receipt:
    unit_id = row_unit_id(row)
    stmt = row_statement_text(row)
    stmt_hash = sha256_text(stmt)
    run_dir = cfg.runs_dir / unit_id
    run_dir.mkdir(parents=True, exist_ok=True)
    row_path = run_dir / f"{unit_id}.row.json"
    row_path.write_text(json.dumps(row, indent=2, sort_keys=True), encoding="utf-8")

    # 1. Deterministic solvers first (0 tokens)
    matches = registry.match(row)
    for spec in matches:
        if ledger.has_failed(stmt_hash, spec.name):
            continue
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
            ledger.record(rec)
            continue

        lint = prelint_lean(sres.lean_path)
        proof_hash = sha256_file(sres.lean_path)
        if not lint.ok:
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
                failure_reason="; ".join(lint.errors[:3]),
                metadata={"size_bytes": lint.size_bytes, "lean_path": str(sres.lean_path)},
            )
            ledger.record(rec)
            continue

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
            ledger.record(rec)
            continue

        status = "verified"
        if submit and not standalone_lean:
            sub = bridge.submit(unit_id, sres.lean_path)
            status = "submitted" if sub.rc == 0 else "verified"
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
        ledger.record(rec)
        return rec

    # 2. Model-agnostic AI fallback (only if configured)
    if cfg.ai_providers:
        ares = dispatch_agent(cfg, unit_id, stmt)
        if ares.ok and ares.lean_code:
            cand = run_dir / f"{unit_id.replace('-', '_')}_ai.lean"
            cand.write_text(ares.lean_code + "\n", encoding="utf-8")
            lint = prelint_lean(cand)
            proof_hash = sha256_file(cand)
            if not lint.ok:
                rec = Receipt(
                    unit_id=unit_id,
                    family="ai-fallback",
                    statement_sha256=stmt_hash,
                    solver=f"ai:{ares.model}",
                    provider=ares.provider,
                    status="lint_fail",
                    lean_rc=1,
                    elapsed_s=ares.elapsed_s,
                    proof_sha256=proof_hash,
                    failure_reason="; ".join(lint.errors[:3]),
                )
                ledger.record(rec)
                return rec
            chk = (
                bridge.check_standalone_lean(cand)
                if standalone_lean
                else bridge.check(unit_id, cand)
            )
            status = "verified" if chk.rc == 0 else "hypothesis_failed"
            if chk.rc == 0 and submit and not standalone_lean:
                sub = bridge.submit(unit_id, cand)
                status = "submitted" if sub.rc == 0 else "verified"
            rec = Receipt(
                unit_id=unit_id,
                family="ai-fallback",
                statement_sha256=stmt_hash,
                solver=f"ai:{ares.model}",
                provider=ares.provider,
                status=status,
                lean_rc=chk.rc,
                elapsed_s=ares.elapsed_s + chk.elapsed_s,
                proof_sha256=proof_hash,
                failure_reason="" if chk.rc == 0 else (chk.stderr.strip() or chk.stdout.strip())[:400],
            )
            ledger.record(rec)
            return rec

    rec = Receipt(
        unit_id=unit_id,
        family="unmatched",
        statement_sha256=stmt_hash,
        solver="none",
        provider="none",
        status="no_solver",
        lean_rc=None,
        elapsed_s=0.0,
        failure_reason="no deterministic solver matched and no AI provider succeeded",
    )
    ledger.record(rec)
    return rec


def run_loop(cfg: Config, *, once: bool = True, submit: bool = False, unit_id: str | None = None, hard: bool = False) -> int:
    registry = SolverRegistry(cfg.root / "solvers")
    bridge = UpstreamBridge(cfg.pnp_repo, handle=cfg.pnp_handle, model=cfg.pnp_model)
    ok, msg = bridge.is_ready()
    if not ok:
        print(f"ERROR: {msg}")
        return 1
    ledger = Ledger(cfg.ledger_path)
    try:
        while True:
            row, res = bridge.next_unit(unit_id=unit_id, hard=hard)
            if row is None:
                print(f"desk next returned rc={res.rc}: {(res.stderr or res.stdout).strip()[:200]}")
                if once:
                    return 1
                time.sleep(10)
                continue
            rec = process_row(cfg, registry, bridge, ledger, row, submit=submit)
            print(f"{rec.unit_id} | solver={rec.solver} | status={rec.status} | {rec.elapsed_s:.2f}s | {rec.failure_reason}")
            if rec.status == "no_solver" and not submit:
                bridge.release(rec.unit_id, "no_solver")
            if once:
                return 0 if rec.status in ("verified", "submitted") else 2
    finally:
        ledger.close()
