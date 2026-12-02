"""Unit and integration tests for Zama (stdlib unittest, zero external deps)."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zama_core.config import load_config
from zama_core.ledger import Ledger, Receipt, sha256_text
from zama_core.registry import SolverRegistry
from zama_core.upstream import prelint_lean


class TestPreLint(unittest.TestCase):
    def test_valid_proof_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "ok.lean"
            p.write_text(
                "import Mathlib\n\nset_option maxHeartbeats 0 in\ntheorem t : True := trivial\n",
                encoding="utf-8",
            )
            res = prelint_lean(p)
            self.assertTrue(res.ok, res.errors)

    def test_rejects_disallowed_set_option_and_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "bad.lean"
            p.write_text(
                "import Mathlib\n\nset_option linter.style.nameCheck false\n"
                "set_option maxHeartbeats 0\ntheorem t : True := by sorry\n",
                encoding="utf-8",
            )
            res = prelint_lean(p)
            self.assertFalse(res.ok)
            joined = "\n".join(res.errors)
            self.assertIn("set_option", joined)
            self.assertIn("sorry", joined)


class TestLedger(unittest.TestCase):
    def test_record_dedup_and_jsonl_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            l1 = Ledger(tdp / "a.sqlite")
            rec = Receipt(
                unit_id="L-fixture-1",
                family="L-lib-notcover6",
                statement_sha256=sha256_text("stmt"),
                solver="notcover6",
                provider="deterministic",
                status="verified",
                lean_rc=0,
                elapsed_s=1.23,
                proof_sha256="abc123",
            )
            self.assertTrue(l1.record(rec))
            self.assertFalse(l1.record(rec))  # deduplicated

            fail_rec = Receipt(
                unit_id="L-fixture-2",
                family="L-lib-notcover6",
                statement_sha256=sha256_text("stmt2"),
                solver="notcover6",
                provider="deterministic",
                status="solver_fail",
                lean_rc=None,
                elapsed_s=0.1,
                failure_reason="no clique",
            )
            l1.record(fail_rec)
            self.assertTrue(l1.has_failed(sha256_text("stmt2"), "notcover6"))

            jsonl = tdp / "export.jsonl"
            self.assertEqual(l1.export_jsonl(jsonl), 2)
            l1.close()

            l2 = Ledger(tdp / "b.sqlite")
            added, skipped = l2.import_jsonl(jsonl)
            self.assertEqual((added, skipped), (2, 0))
            added2, skipped2 = l2.import_jsonl(jsonl)
            self.assertEqual((added2, skipped2), (0, 2))
            l2.close()


class TestRegistryAndSolvers(unittest.TestCase):
    def test_discovers_and_solves_notcover6_fixture(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        names = {s.name for s in reg.solvers}
        self.assertIn("notcover6", names)
        self.assertIn("foud6", names)

        fixture = ROOT / "tests" / "fixtures" / "sample_notcover6.json"
        row = json.loads(fixture.read_text(encoding="utf-8"))
        matches = reg.match(row)
        self.assertEqual([m.name for m in matches], ["notcover6"])

        with tempfile.TemporaryDirectory() as td:
            res = reg.run(matches[0], fixture, Path(td))
            self.assertTrue(res.ok, res.reason)
            self.assertIsNotNone(res.lean_path)
            lint = prelint_lean(res.lean_path)
            self.assertTrue(lint.ok, lint.errors)


class TestConfig(unittest.TestCase):
    def test_defaults(self) -> None:
        cfg = load_config(ROOT)
        self.assertEqual(cfg.root, ROOT.resolve())


if __name__ == "__main__":
    unittest.main()
