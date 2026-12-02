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
from zama_core.distill import family_signature, find_unknown_families, slug_from_signature
from zama_core.ledger import Ledger, Receipt, sha256_text
from zama_core.race import EventLog, fetch_board
from zama_core.registry import SolverRegistry
from zama_core.tui import render_snapshot_text
from zama_core.upstream import prelint_lean
from zama_core.watch import guard_lean_processes, parse_etime_seconds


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
    def test_discovers_all_ten_solvers_and_solves_notcover6_fixture(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        names = {s.name for s in reg.solvers}
        expected = {
            "andcount", "cover6", "foud6", "hull", "notcover6",
            "onerow", "onerowl", "oneside", "sixl", "twolit",
        }
        self.assertTrue(expected.issubset(names), f"missing: {expected - names}")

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


class TestRaceAndTUI(unittest.TestCase):
    def test_board_loader_event_log_and_tui_snapshot(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            board_file = tdp / "board.json"
            fixture = json.loads((ROOT / "tests" / "fixtures" / "sample_notcover6.json").read_text(encoding="utf-8"))
            board_file.write_text(json.dumps({"units": [fixture]}), encoding="utf-8")
            rows = fetch_board(str(board_file))
            self.assertEqual(len(rows), 1)
            self.assertEqual(rows[0]["id"], "L-fixture-1")

            ev = EventLog(tdp / "runs" / "events.jsonl")
            ev.emit(worker="w1", unit_id="L-fixture-1", solver="notcover6", phase="done", status="verified", elapsed_s=1.5, detail="2558 B")

            import os
            old_led = os.environ.get("ZAMA_LEDGER")
            old_runs = os.environ.get("ZAMA_RUNS_DIR")
            try:
                os.environ["ZAMA_LEDGER"] = str(tdp / "ledger.sqlite")
                os.environ["ZAMA_RUNS_DIR"] = str(tdp / "runs")
                cfg = load_config(ROOT)
                snap = render_snapshot_text(cfg)
                self.assertIn("ZAMA LIVE", snap)
                self.assertIn("L-fixture-1", snap)
                self.assertIn("solvers=10", snap)
            finally:
                if old_led is None:
                    os.environ.pop("ZAMA_LEDGER", None)
                else:
                    os.environ["ZAMA_LEDGER"] = old_led
                if old_runs is None:
                    os.environ.pop("ZAMA_RUNS_DIR", None)
                else:
                    os.environ["ZAMA_RUNS_DIR"] = old_runs


class TestDistillAndWatch(unittest.TestCase):
    def test_unknown_family_grouping_and_slug(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        board = [
            {"id": "L-new-1", "title": "Novel 9-bit table 123 has parity 1"},
            {"id": "L-new-2", "title": "Novel 9-bit table 456 has parity 0"},
            {"id": "L-new-3", "title": "One-off mystery 7"},
        ]
        unknowns = find_unknown_families(reg, board, min_open=2)
        self.assertEqual(len(unknowns), 1)
        sig, rows = unknowns[0]
        self.assertEqual(len(rows), 2)
        self.assertEqual(sig, "Novel <N>-bit table <N> has parity <N>")
        self.assertTrue(slug_from_signature(sig).startswith("auto_novel_bit_table_has_"))

    def test_etime_parser_and_dry_run_guard(self) -> None:
        self.assertEqual(parse_etime_seconds("02:15"), 135)
        self.assertEqual(parse_etime_seconds("01:02:03"), 3723)
        self.assertEqual(parse_etime_seconds("2-00:00:10"), 172810)
        flagged = guard_lean_processes(max_rss_mb=999_999, max_secs=999_999, dry_run=True)
        self.assertEqual(flagged, [])


class TestConfig(unittest.TestCase):
    def test_defaults(self) -> None:
        cfg = load_config(ROOT)
        self.assertEqual(cfg.root, ROOT.resolve())


if __name__ == "__main__":
    unittest.main()
