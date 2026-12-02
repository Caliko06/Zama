"""Deterministic, verifiable research ledger (SQLite + portable JSONL)."""
from __future__ import annotations

import hashlib
import json
import sqlite3
import time
from dataclasses import dataclass, asdict
from pathlib import Path
from typing import Any


SCHEMA = """
CREATE TABLE IF NOT EXISTS receipts (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    created_at TEXT NOT NULL,
    unit_id TEXT NOT NULL,
    family TEXT NOT NULL,
    statement_sha256 TEXT NOT NULL,
    solver TEXT NOT NULL,
    provider TEXT NOT NULL,
    status TEXT NOT NULL,
    lean_rc INTEGER,
    elapsed_s REAL NOT NULL,
    proof_sha256 TEXT NOT NULL,
    failure_reason TEXT NOT NULL,
    metadata_json TEXT NOT NULL,
    UNIQUE(statement_sha256, solver, provider, status, proof_sha256, failure_reason)
);
CREATE INDEX IF NOT EXISTS idx_receipts_unit ON receipts(unit_id);
CREATE INDEX IF NOT EXISTS idx_receipts_stmt ON receipts(statement_sha256);
CREATE INDEX IF NOT EXISTS idx_receipts_status ON receipts(status);

CREATE TABLE IF NOT EXISTS units (
    unit_id TEXT PRIMARY KEY,
    family TEXT NOT NULL DEFAULT '',
    statement_sha256 TEXT NOT NULL DEFAULT '',
    state TEXT NOT NULL,
    solver TEXT NOT NULL DEFAULT '',
    solver_digest TEXT NOT NULL DEFAULT '',
    lean_path TEXT NOT NULL DEFAULT '',
    worker TEXT NOT NULL DEFAULT '',
    attempts INTEGER NOT NULL DEFAULT 0,
    next_retry_at REAL NOT NULL DEFAULT 0.0,
    started_at REAL NOT NULL DEFAULT 0.0,
    updated_at REAL NOT NULL DEFAULT 0.0,
    detail TEXT NOT NULL DEFAULT ''
);
CREATE INDEX IF NOT EXISTS idx_units_state ON units(state);

CREATE TABLE IF NOT EXISTS waves (
    wave_hash TEXT PRIMARY KEY,
    signature TEXT NOT NULL DEFAULT '',
    match_regex TEXT NOT NULL DEFAULT '',
    solver TEXT NOT NULL DEFAULT '',
    state TEXT NOT NULL,
    open_count INTEGER NOT NULL DEFAULT 0,
    sample_id TEXT NOT NULL DEFAULT '',
    title TEXT NOT NULL DEFAULT '',
    reason TEXT NOT NULL DEFAULT '',
    solver_mtime REAL NOT NULL DEFAULT 0.0,
    updated_at REAL NOT NULL DEFAULT 0.0
);
CREATE INDEX IF NOT EXISTS idx_waves_state ON waves(state);

CREATE TABLE IF NOT EXISTS nodes (
    name TEXT PRIMARY KEY,
    target TEXT NOT NULL,
    healthy INTEGER NOT NULL DEFAULT 1,
    down_until REAL NOT NULL DEFAULT 0.0,
    last_error TEXT NOT NULL DEFAULT '',
    updated_at REAL NOT NULL DEFAULT 0.0
);
"""


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


@dataclass
class Receipt:
    unit_id: str
    family: str
    statement_sha256: str
    solver: str
    provider: str
    status: str  # verified | submitted | lint_fail | lean_fail | solver_fail | hypothesis_failed | no_solver
    lean_rc: int | None
    elapsed_s: float
    proof_sha256: str = ""
    failure_reason: str = ""
    metadata: dict[str, Any] | None = None
    created_at: str = ""

    def __post_init__(self) -> None:
        if not self.created_at:
            self.created_at = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
        if self.metadata is None:
            self.metadata = {}


class Ledger:
    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._conn = sqlite3.connect(str(self.db_path), timeout=5.0, check_same_thread=False)
        self._conn.row_factory = sqlite3.Row
        self._conn.execute("PRAGMA journal_mode=WAL")
        self._conn.execute("PRAGMA synchronous=NORMAL")
        self._conn.execute("PRAGMA busy_timeout=5000")
        self._conn.executescript(SCHEMA)
        self._conn.commit()

    def close(self) -> None:
        self._conn.close()

    def record(self, receipt: Receipt) -> bool:
        """Insert a receipt. Returns True if newly inserted, False if duplicate."""
        cur = self._conn.execute(
            """
            INSERT OR IGNORE INTO receipts (
                created_at, unit_id, family, statement_sha256, solver, provider,
                status, lean_rc, elapsed_s, proof_sha256, failure_reason, metadata_json
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                receipt.created_at,
                receipt.unit_id,
                receipt.family,
                receipt.statement_sha256,
                receipt.solver,
                receipt.provider,
                receipt.status,
                receipt.lean_rc,
                round(float(receipt.elapsed_s), 3),
                receipt.proof_sha256,
                receipt.failure_reason,
                json.dumps(receipt.metadata or {}, sort_keys=True),
            ),
        )
        self._conn.commit()
        return cur.rowcount > 0

    def has_failed(self, statement_sha256: str, solver: str) -> bool:
        row = self._conn.execute(
            """
            SELECT 1 FROM receipts
            WHERE statement_sha256 = ? AND solver = ?
              AND status IN ('solver_fail', 'lint_fail', 'lean_fail', 'hypothesis_failed')
            LIMIT 1
            """,
            (statement_sha256, solver),
        ).fetchone()
        return row is not None

    def clear_failures(self, solver: str, unit_ids: list[str] | None = None) -> int:
        """Remove failure tombstones for a solver (e.g. after solver source updates) so units can retry."""
        if unit_ids:
            placeholders = ",".join("?" for _ in unit_ids)
            cur = self._conn.execute(
                f"""
                DELETE FROM receipts
                WHERE solver = ? AND unit_id IN ({placeholders})
                  AND status IN ('solver_fail', 'lint_fail', 'lean_fail', 'hypothesis_failed')
                """,
                (solver, *unit_ids),
            )
        else:
            cur = self._conn.execute(
                """
                DELETE FROM receipts
                WHERE solver = ?
                  AND status IN ('solver_fail', 'lint_fail', 'lean_fail', 'hypothesis_failed')
                """,
                (solver,),
            )
        self._conn.commit()
        return cur.rowcount

    def summary(self) -> dict[str, Any]:
        rows = self._conn.execute(
            "SELECT status, COUNT(*) AS n FROM receipts GROUP BY status ORDER BY n DESC"
        ).fetchall()
        by_solver = self._conn.execute(
            "SELECT solver, status, COUNT(*) AS n FROM receipts GROUP BY solver, status ORDER BY solver, status"
        ).fetchall()
        total = sum(r["n"] for r in rows)
        return {
            "total": total,
            "by_status": {r["status"]: r["n"] for r in rows},
            "by_solver": [dict(r) for r in by_solver],
        }

    def recent(self, limit: int = 20) -> list[dict[str, Any]]:
        rows = self._conn.execute(
            "SELECT * FROM receipts ORDER BY id DESC LIMIT ?", (limit,)
        ).fetchall()
        return [dict(r) for r in rows]

    # --- Explicit autonomous state machine tables (units, waves, nodes) ---

    def upsert_unit(
        self,
        unit_id: str,
        *,
        state: str,
        family: str = "",
        statement_sha256: str = "",
        solver: str = "",
        solver_digest: str = "",
        lean_path: str = "",
        worker: str = "",
        detail: str = "",
        next_retry_at: float = 0.0,
        inc_attempt: bool = False,
    ) -> None:
        now = time.time()
        existing = self._conn.execute(
            "SELECT attempts, started_at, family, statement_sha256, solver, solver_digest, lean_path FROM units WHERE unit_id = ?",
            (unit_id,),
        ).fetchone()
        attempts = (int(existing["attempts"]) if existing else 0) + (1 if inc_attempt else 0)
        started_at = float(existing["started_at"]) if (existing and float(existing["started_at"]) > 0 and state not in ("DISCOVERED", "SOLVING")) else now
        self._conn.execute(
            """
            INSERT INTO units (
                unit_id, family, statement_sha256, state, solver, solver_digest,
                lean_path, worker, attempts, next_retry_at, started_at, updated_at, detail
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(unit_id) DO UPDATE SET
                family = CASE WHEN excluded.family != '' THEN excluded.family ELSE units.family END,
                statement_sha256 = CASE WHEN excluded.statement_sha256 != '' THEN excluded.statement_sha256 ELSE units.statement_sha256 END,
                state = excluded.state,
                solver = CASE WHEN excluded.solver != '' THEN excluded.solver ELSE units.solver END,
                solver_digest = CASE WHEN excluded.solver_digest != '' THEN excluded.solver_digest ELSE units.solver_digest END,
                lean_path = CASE WHEN excluded.lean_path != '' THEN excluded.lean_path ELSE units.lean_path END,
                worker = CASE WHEN excluded.worker != '' THEN excluded.worker ELSE units.worker END,
                attempts = excluded.attempts,
                next_retry_at = excluded.next_retry_at,
                started_at = excluded.started_at,
                updated_at = excluded.updated_at,
                detail = excluded.detail
            """,
            (
                unit_id, family, statement_sha256, state, solver, solver_digest,
                lean_path, worker, attempts, next_retry_at, started_at, now, detail[:240],
            ),
        )
        self._conn.commit()

    def get_unit(self, unit_id: str) -> dict[str, Any] | None:
        row = self._conn.execute("SELECT * FROM units WHERE unit_id = ?", (unit_id,)).fetchone()
        return dict(row) if row else None

    def active_units(self, limit: int = 40) -> list[dict[str, Any]]:
        rows = self._conn.execute(
            """
            SELECT * FROM units
            WHERE state IN ('DISCOVERED', 'SOLVING', 'QUEUED_LEAN', 'VERIFYING', 'QUEUED_SUBMIT', 'SUBMITTING')
            ORDER BY updated_at DESC LIMIT ?
            """,
            (limit,),
        ).fetchall()
        return [dict(r) for r in rows]

    def recent_units(self, done_window_s: float = 600.0, limit: int = 40) -> list[dict[str, Any]]:
        cutoff = time.time() - done_window_s
        rows = self._conn.execute(
            """
            SELECT * FROM units
            WHERE state IN ('DISCOVERED', 'SOLVING', 'QUEUED_LEAN', 'VERIFYING', 'QUEUED_SUBMIT', 'SUBMITTING')
               OR updated_at >= ?
            ORDER BY
                CASE WHEN state IN ('DISCOVERED', 'SOLVING', 'QUEUED_LEAN', 'VERIFYING', 'QUEUED_SUBMIT', 'SUBMITTING') THEN 0 ELSE 1 END,
                updated_at DESC
            LIMIT ?
            """,
            (cutoff, limit),
        ).fetchall()
        return [dict(r) for r in rows]

    def pending_submit_units(self) -> list[dict[str, Any]]:
        """Return verified units waiting for PR submission (survives crashes and transient submit_fail)."""
        now = time.time()
        rows = self._conn.execute(
            """
            SELECT * FROM units
            WHERE state IN ('VERIFIED_PENDING_SUBMIT', 'QUEUED_SUBMIT', 'SUBMITTING')
              AND lean_path != ''
              AND next_retry_at <= ?
            ORDER BY updated_at ASC
            """,
            (now,),
        ).fetchall()
        return [dict(r) for r in rows]

    def recover_stale_units(self) -> dict[str, int]:
        """Reconcile in-flight units left behind after a crash/restart so nothing stays wedged in the TUI."""
        now = time.time()
        # Any SUBMITTING/QUEUED_SUBMIT unit goes back to VERIFIED_PENDING_SUBMIT for immediate retry
        cur_sub = self._conn.execute(
            """
            UPDATE units
            SET state = 'VERIFIED_PENDING_SUBMIT', next_retry_at = 0.0, updated_at = ?, detail = 'recovered after restart'
            WHERE state IN ('QUEUED_SUBMIT', 'SUBMITTING') AND lean_path != ''
            """,
            (now,),
        )
        # Any SOLVING/QUEUED_LEAN/VERIFYING unit is reset to DISCOVERED so it re-enters cleanly (no ghost rows)
        cur_act = self._conn.execute(
            """
            UPDATE units
            SET state = 'DISCOVERED', updated_at = ?, detail = 'recovered after restart'
            WHERE state IN ('SOLVING', 'QUEUED_LEAN', 'VERIFYING')
            """,
            (now,),
        )
        self._conn.commit()
        return {"submit_recovered": cur_sub.rowcount, "active_recovered": cur_act.rowcount}

    def upsert_wave(
        self,
        wave_hash: str,
        *,
        state: str,
        signature: str = "",
        match_regex: str = "",
        solver: str = "",
        open_count: int = 0,
        sample_id: str = "",
        title: str = "",
        reason: str = "",
        solver_mtime: float = 0.0,
    ) -> None:
        self._conn.execute(
            """
            INSERT INTO waves (
                wave_hash, signature, match_regex, solver, state,
                open_count, sample_id, title, reason, solver_mtime, updated_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(wave_hash) DO UPDATE SET
                signature = CASE WHEN excluded.signature != '' THEN excluded.signature ELSE waves.signature END,
                match_regex = CASE WHEN excluded.match_regex != '' THEN excluded.match_regex ELSE waves.match_regex END,
                solver = CASE WHEN excluded.solver != '' THEN excluded.solver ELSE waves.solver END,
                state = excluded.state,
                open_count = excluded.open_count,
                sample_id = CASE WHEN excluded.sample_id != '' THEN excluded.sample_id ELSE waves.sample_id END,
                title = CASE WHEN excluded.title != '' THEN excluded.title ELSE waves.title END,
                reason = excluded.reason,
                solver_mtime = excluded.solver_mtime,
                updated_at = excluded.updated_at
            """,
            (
                wave_hash, signature, match_regex, solver, state,
                open_count, sample_id, title[:200], reason[:240], solver_mtime, time.time(),
            ),
        )
        self._conn.commit()

    def list_waves(self, state: str | None = None) -> list[dict[str, Any]]:
        if state:
            rows = self._conn.execute("SELECT * FROM waves WHERE state = ? ORDER BY updated_at DESC", (state,)).fetchall()
        else:
            rows = self._conn.execute("SELECT * FROM waves ORDER BY updated_at DESC").fetchall()
        return [dict(r) for r in rows]

    def upsert_node(
        self,
        name: str,
        target: str,
        *,
        healthy: bool,
        down_until: float = 0.0,
        last_error: str = "",
    ) -> None:
        self._conn.execute(
            """
            INSERT INTO nodes (name, target, healthy, down_until, last_error, updated_at)
            VALUES (?, ?, ?, ?, ?, ?)
            ON CONFLICT(name) DO UPDATE SET
                target = excluded.target,
                healthy = excluded.healthy,
                down_until = excluded.down_until,
                last_error = excluded.last_error,
                updated_at = excluded.updated_at
            """,
            (name, target, 1 if healthy else 0, down_until, last_error[:200], time.time()),
        )
        self._conn.commit()

    def list_nodes(self) -> list[dict[str, Any]]:
        rows = self._conn.execute("SELECT * FROM nodes ORDER BY name ASC").fetchall()
        return [dict(r) for r in rows]

    def export_jsonl(self, out_path: Path) -> int:
        rows = self._conn.execute("SELECT * FROM receipts ORDER BY id ASC").fetchall()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("w", encoding="utf-8") as f:
            for r in rows:
                obj = {
                    "created_at": r["created_at"],
                    "unit_id": r["unit_id"],
                    "family": r["family"],
                    "statement_sha256": r["statement_sha256"],
                    "solver": r["solver"],
                    "provider": r["provider"],
                    "status": r["status"],
                    "lean_rc": r["lean_rc"],
                    "elapsed_s": r["elapsed_s"],
                    "proof_sha256": r["proof_sha256"],
                    "failure_reason": r["failure_reason"],
                    "metadata": json.loads(r["metadata_json"]),
                }
                f.write(json.dumps(obj, sort_keys=True) + "\n")
        return len(rows)

    def import_jsonl(self, in_path: Path) -> tuple[int, int]:
        added = 0
        skipped = 0
        with in_path.open("r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                obj = json.loads(line)
                rec = Receipt(
                    created_at=obj.get("created_at", ""),
                    unit_id=obj["unit_id"],
                    family=obj.get("family", "unknown"),
                    statement_sha256=obj["statement_sha256"],
                    solver=obj["solver"],
                    provider=obj.get("provider", "deterministic"),
                    status=obj["status"],
                    lean_rc=obj.get("lean_rc"),
                    elapsed_s=float(obj.get("elapsed_s", 0.0)),
                    proof_sha256=obj.get("proof_sha256", ""),
                    failure_reason=obj.get("failure_reason", ""),
                    metadata=obj.get("metadata") or {},
                )
                if self.record(rec):
                    added += 1
                else:
                    skipped += 1
        return added, skipped
