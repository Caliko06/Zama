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
        self._conn = sqlite3.connect(str(self.db_path))
        self._conn.row_factory = sqlite3.Row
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
