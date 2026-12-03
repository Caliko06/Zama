"""Unit and integration tests for Zama (stdlib unittest, zero external deps)."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zama_core.autoprobe import check_imports_ok, check_statement_match, title_to_regex
from zama_core.config import load_config
from zama_core.distill import family_signature, find_unknown_families, slug_from_signature
from zama_core.fleet import parse_fleet_spec, select_node
from zama_core.ledger import Ledger, Receipt, sha256_text
from zama_core.race import EventLog, fetch_board
from zama_core.registry import SolverRegistry
from zama_core.tui import compute_gap_race, extract_active_units, render_snapshot_text, render_stage_bar
from zama_core.upstream import CommandResult, UpstreamBridge, prelint_lean
from zama_core.vigia import evaluate_once, is_stealth, set_stealth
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

    def test_all_solver_manifests_valid_and_priority_sorted(self) -> None:
        import re as _re
        from zama_core.distill import family_signature

        reg = SolverRegistry(ROOT / "solvers")
        self.assertGreaterEqual(len(reg.solvers), 13)
        prios = [(s.priority, s.name) for s in reg.solvers]
        self.assertEqual(prios, sorted(prios))
        for s in reg.solvers:
            _re.compile(s.match_regex)
            self.assertTrue((s.directory / "solver.json").is_file())
        # Verify edge-list normalization collapses variable-length edge lists into one wave
        s1 = family_signature({"title": "Can one NOT gate shorten edge detection on 0-3 0-4 1-4 2-4?"})
        s2 = family_signature({"title": "Can one NOT gate shorten edge detection on 0-1 1-2 2-3 3-4 4-5?"})
        self.assertEqual(s1, s2)
        self.assertIn("<LIST>", s1)

    def test_backlog_hard_staging_gate(self) -> None:
        from zama_core.race import _is_backlog_hard
        now = 1796300000.0
        # 5 hours old hard unit -> stage when stage_hours=2
        old_hard = {"level": "hard", "posted_at": "2026-12-02T00:00:00Z"}
        self.assertTrue(_is_backlog_hard(old_hard, 2.0, now=now))
        self.assertFalse(_is_backlog_hard(old_hard, 0.0, now=now))
        # Old non-hard unit nobody touched -> gatekeep; one someone holds -> ship immediately
        old_solid = {"level": "solid", "posted_at": "2026-12-02T00:00:00Z"}
        self.assertTrue(_is_backlog_hard(old_solid, 2.0, now=now))
        self.assertFalse(_is_backlog_hard({**old_solid, "held": 1, "holders": ["x"]}, 2.0, now=now))
        # Fresh hard unit (10 min old) -> ship immediately!
        from datetime import datetime, timezone
        fresh_iso = datetime.fromtimestamp(now - 600, tz=timezone.utc).isoformat()
        self.assertFalse(_is_backlog_hard({"level": "hard", "posted_at": fresh_iso}, 2.0, now=now))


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
                self.assertIn("ZAMA SHIPPING", snap)
                self.assertIn("L-fixture-1", snap)
                self.assertIn(f"solvers={len(SolverRegistry(ROOT / 'solvers').solvers)}", snap)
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


class TestAutoprobeAndFoud6(unittest.TestCase):
    def test_statement_match_accepts_exact_and_rejects_arity_mismatch(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lean_ok = Path(td) / "ok.lean"
            lean_ok.write_text(
                "import PEqualNP.Defs\n"
                "theorem PEqualNP.Outside.V_test : "
                "(∃ C, PEqualNP.MetaComplexity.FanInTwo C ∧ "
                "PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ "
                "PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 42 (6 * i.val + j.val)) C) := sorry\n",
                encoding="utf-8",
            )
            row_fin6 = {
                "id": "L-meta-1",
                "template": (
                    "theorem PEqualNP.Outside.V_test : "
                    "(∃ C, PEqualNP.MetaComplexity.FanInTwo C ∧ "
                    "PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧ "
                    "PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 42 (6 * i.val + j.val)) C)"
                ),
            }
            ok, msg = check_statement_match(lean_ok, row_fin6, k=5)
            self.assertTrue(ok, msg)

            row_fin5 = {
                "id": "L-meta-2",
                "template": (
                    "theorem PEqualNP.Outside.V_test : "
                    "(∃ C, PEqualNP.MetaComplexity.FanInTwo C ∧ "
                    "PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ "
                    "PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 42 (5 * i.val + j.val)) C)"
                ),
            }
            ok5, msg5 = check_statement_match(lean_ok, row_fin5, k=5)
            self.assertFalse(ok5)
            self.assertIn("ReadsBack", msg5)

            ok_imp, imp_msg = check_imports_ok(lean_ok, row_fin6)
            self.assertTrue(ok_imp, imp_msg)

    def test_registry_hot_reloads_auto_waves(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            auto_path = Path(td) / "auto_waves.json"
            reg = SolverRegistry(ROOT / "solvers", auto_waves_path=auto_path)
            novel_row = {"id": "L-meta-99", "title": "Experimental 6x6 variant table 12345"}
            self.assertEqual(reg.match(novel_row), [])

            auto_path.write_text(
                json.dumps([{"wave_hash": "abc1234567", "match_regex": title_to_regex(novel_row["title"]), "solver": "foud6"}]),
                encoding="utf-8",
            )
            reg.reload()
            self.assertEqual([s.name for s in reg.match(novel_row)], ["foud6"])

    def test_foud6_detects_not_modes_and_strips_notbracket_for_anynot(self) -> None:
        import importlib.util

        spec = importlib.util.spec_from_file_location("foud6_solve", ROOT / "solvers" / "foud6" / "solve.py")
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)

        _, t1, _, m1 = mod.extract_T_and_hint({"id": "L-meta-1", "template": "Nat.testBit 99 (6 * i) notCount C ≤ 1"})
        _, t2, _, m2 = mod.extract_T_and_hint({"id": "L-meta-2", "template": "Nat.testBit 99 (6 * i) notCount C ≤ 2"})
        _, t0, _, m0 = mod.extract_T_and_hint({"id": "L-meta-3", "template": "Nat.testBit 99 (6 * i) ReadsBack 12"})
        self.assertEqual((t1, m1), (99, 1))
        self.assertEqual((t2, m2), (99, 2))
        self.assertEqual((t0, m0), (99, 0))

        dummy_data = {"dag": [{"M": (1 << 36) - 1, "K": 1, "lanes": []}], "K": 1, "k": 2, "gates": [[0, 0, 1]], "out_wire": 12}
        src_any = mod.emit_lean("V_test__k2", 99, dummy_data, max_not=0)
        self.assertNotIn("NotBracket", src_any)
        self.assertNotIn("notCount", src_any)
        src_two = mod.emit_lean("V_test__k2", 99, dummy_data, max_not=2)
        self.assertIn("notCount C ≤ 2", src_two)


class TestSubmitRetryAndTuiExpiry(unittest.TestCase):
    def test_submit_retries_once_on_remote_unpack_failed(self) -> None:
        bridge = UpstreamBridge(ROOT)
        calls = []

        def fake_run(args, timeout_s=300):
            calls.append(args)
            if len(calls) == 1:
                return CommandResult(1, "", "error: remote unpack failed: index-pack failed", 0.1)
            return CommandResult(0, "PR opened", "", 0.1)

        bridge._run = fake_run  # type: ignore[method-assign]
        res = bridge.submit("L-test-1", ROOT / "README.md", retries=1)
        self.assertEqual(res.rc, 0)
        self.assertEqual(len(calls), 2)

    def test_tui_active_units_expire_stale_and_close_terminal(self) -> None:
        now = 1000.0
        events = [
            {"unit_id": "L-stale-1", "status": "running", "epoch": now - 200.0},
            {"unit_id": "L-live-2", "status": "checking", "epoch": now - 30.0},
            {"unit_id": "L-done-3", "status": "running", "epoch": now - 20.0},
            {"unit_id": "L-done-3", "status": "submit_fail", "epoch": now - 10.0},
        ]
        active = extract_active_units(events, now=now, ttl_s=150.0)
        self.assertEqual([a["unit_id"] for a in active], ["L-live-2"])

    def test_stage_bars_and_gap_race_verdicts(self) -> None:
        self.assertIn("○", render_stage_bar("check", "checking"))
        self.assertIn("●", render_stage_bar("pr", "submitted"))
        self.assertIn("✗", render_stage_bar("check", "lean_fail"))

        prs = [
            {"title": "Prove L-meta-1", "author": {"login": "alice"}, "createdAt": "2026-12-01T10:00:00Z"},
            {"title": "Prove L-meta-1", "author": {"login": "bob"}, "createdAt": "2026-12-01T10:00:25Z"},
            {"title": "Prove L-meta-2", "author": {"login": "alice"}, "createdAt": "2026-12-01T10:01:00Z"},
        ]
        race = compute_gap_race("alice", prs)
        by_uid = {r["unit_id"]: r for r in race}
        self.assertEqual(by_uid["L-meta-1"]["verdict"], "LEAD")
        self.assertEqual(by_uid["L-meta-1"]["delta_s"], 25)
        self.assertEqual(by_uid["L-meta-2"]["verdict"], "ALONE")


class TestShippingVigiaFleetAndSolveAhead(unittest.TestCase):
    def test_fleet_parsing_and_deterministic_partition(self) -> None:
        nodes = parse_fleet_spec("local:1,air@10.0.0.2:2,root@pod:24566:3")
        self.assertEqual(len(nodes), 3)
        self.assertEqual((nodes[0].name, nodes[0].weight), ("local", 1))
        self.assertEqual((nodes[1].port, nodes[1].weight), (22, 2))
        self.assertEqual((nodes[2].port, nodes[2].weight), (24566, 3))
        n1 = select_node(nodes, "L-meta-42")
        n2 = select_node(nodes, "L-meta-42")
        self.assertEqual(n1, n2)

    def test_solve_ahead_falls_back_to_unleased_when_lease_declined(self) -> None:
        bridge = UpstreamBridge(ROOT)
        seen_cmds: list[list[str]] = []

        def fake_run(args, timeout_s=300):
            seen_cmds.append(args)
            if args[0] == "next":
                return CommandResult(1, "", "already leased", 0.05)
            return CommandResult(0, "PR opened", "", 0.05)

        bridge._run = fake_run  # type: ignore[method-assign]
        res = bridge.submit_ahead("L-meta-77", ROOT / "README.md")
        self.assertEqual(res.rc, 0)
        self.assertEqual(seen_cmds[0], ["next", "--another", "--proof-of", "L-meta-77"])
        self.assertEqual(seen_cmds[1][:3], ["submit", "L-meta-77", "--unleased"])

    def test_vigia_detects_chamba_and_stealth_toggle(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            board_file = tdp / "board.json"
            board_file.write_text(
                json.dumps([
                    {"id": "L-new-1", "title": "Unseen 11-bit circuit 101"},
                    {"id": "L-new-2", "title": "Unseen 11-bit circuit 202"},
                ]),
                encoding="utf-8",
            )
            import os
            old_runs = os.environ.get("ZAMA_RUNS_DIR")
            try:
                os.environ["ZAMA_RUNS_DIR"] = str(tdp / "runs")
                cfg = load_config(ROOT)
                self.assertFalse(is_stealth(cfg))
                self.assertTrue(set_stealth(cfg, True))
                self.assertTrue(is_stealth(cfg))
                self.assertFalse(set_stealth(cfg, False))
                st = evaluate_once(cfg, board_source=str(board_file), min_open=2)
                self.assertEqual(st.event, "CHAMBA")
                self.assertEqual(st.unknown_waves, 1)
            finally:
                if old_runs is None:
                    os.environ.pop("ZAMA_RUNS_DIR", None)
                else:
                    os.environ["ZAMA_RUNS_DIR"] = old_runs


class TestZeroDuplicateGuardAndValue6(unittest.TestCase):
    def test_has_existing_pr_blocks_open_and_merged_ignores_closed(self) -> None:
        import zama_core.race as race_mod
        from unittest.mock import patch

        sample_prs = json.dumps([
            {"title": "Prove L-meta-90001", "state": "OPEN"},
            {"title": "Prove L-meta-90002", "state": "MERGED"},
            {"title": "Prove L-meta-90003", "state": "CLOSED"},
        ])

        class _Proc:
            returncode = 0
            stdout = sample_prs

        race_mod._PR_CACHE_TS = 0.0
        race_mod._PR_CACHE_UNITS = set()
        with patch("zama_core.race.subprocess.run", return_value=_Proc()):
            self.assertTrue(race_mod.has_existing_pr("L-meta-90001", check_desk=False))
            self.assertTrue(race_mod.has_existing_pr("L-meta-90002", check_desk=False))
            self.assertFalse(race_mod.has_existing_pr("L-meta-90003", check_desk=False))
            self.assertFalse(race_mod.has_existing_pr("L-meta-90004", check_desk=False))

    def test_check_statement_match_enforces_hascircuitsize_arity(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "V_meta_1__k8.lean"
            lean_file.write_text(
                "import PEqualNP.Defs\n"
                "theorem PEqualNP.Outside.V_meta_1__k8 : PEqualNP.HasCircuitSize 6 42 8 := by sorry\n",
                encoding="utf-8",
            )
            ok6, _ = check_statement_match(
                lean_file,
                {"id": "L-meta-1", "template": "theorem PEqualNP.Outside.V_meta_1__k@@VALUE@@ : PEqualNP.HasCircuitSize 6 42 @@VALUE@@"},
                k=8,
            )
            ok7, msg7 = check_statement_match(
                lean_file,
                {"id": "L-meta-2", "template": "theorem PEqualNP.Outside.V_meta_2__k@@VALUE@@ : PEqualNP.HasCircuitSize 7 42 @@VALUE@@"},
                k=8,
            )
            self.assertTrue(ok6)
            self.assertFalse(ok7)
            self.assertIn("HasCircuitSize", msg7)

    def test_value6_solver_registered_and_matches_wave(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        row = {
            "id": "L-meta-125770",
            "title": "The six-input function with table 123456789 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller",
        }
        matched = [s.name for s in reg.match(row)]
        self.assertIn("value6", matched)




class TestValue6Solver(unittest.TestCase):
    def test_value6_matches_sample_125881(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        row = json.loads((ROOT / "tests" / "fixtures" / "sample_value6.json").read_text(encoding="utf-8"))
        matched = [s.name for s in reg.match(row)]
        self.assertIn("value6", matched)
        spec = next(s for s in reg.solvers if s.name == "value6")
        self.assertTrue((spec.directory / "cgp6.c").is_file())
        self.assertTrue((spec.directory / "gen10_dev.py").is_file())

    def test_value7_matches_fixture(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        row = json.loads((ROOT / "tests" / "fixtures" / "sample_value7.json").read_text(encoding="utf-8"))
        self.assertIn("value7", [s.name for s in reg.match(row)])
        spec = next(s for s in reg.solvers if s.name == "value7")
        self.assertTrue((spec.directory / "ub7" / "cgp7.c").is_file())

    def test_value6_corpus_all_match(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        corpus = json.loads((ROOT / "benchmarks" / "corpus_value6.json").read_text(encoding="utf-8"))
        self.assertGreaterEqual(len(corpus), 10)
        for row in corpus:
            self.assertIn("value6", [s.name for s in reg.match(row)], row["id"])




class TestBoardCoverageAndFleetHealth(unittest.TestCase):
    def test_foud6_and_notcover6_match_board_titles(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        r_foud = {"id": "L-meta-124621", "title": "Six-by-six table 1162322361 needs exactly VALUE AND/OR/NOT gates with at most one NOT"}
        r_nc6 = {"id": "L-lib-1", "title": "It is false that: Six-bit table with low word 12 and high word 34 has an exact cover by at most 5 axis-aligned subcubes"}
        self.assertIn("foud6", [s.name for s in reg.match(r_foud)])
        self.assertIn("notcover6", [s.name for s in reg.match(r_nc6)])

    def test_auto_waves_caret_regex_matches_hydrated_multiline_row(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            aw = Path(td) / "auto_waves.json"
            aw.write_text(json.dumps([{"solver": "value6", "match_regex": r"^Custom anchored title \d+"}]), encoding="utf-8")
            reg = SolverRegistry(ROOT / "solvers", auto_waves_path=aw)
            row = {"template": "some Lean expr", "title": "Custom anchored title 42"}
            self.assertIn("value6", [s.name for s in reg.match(row)])


    def test_solver_retry_tracker_and_zeroday_queue(self) -> None:
        from zama_core.autoprobe import record_zeroday_wave
        from zama_core.race import SolverRetryTracker

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            sdir = tdp / "solvers" / "demo"
            sdir.mkdir(parents=True)
            sp = sdir / "solve.py"
            sp.write_text("# v1\n", encoding="utf-8")
            tr = SolverRetryTracker(tdp / "solvers")
            tr.record_failure("demo", "L-meta-999")
            self.assertEqual(tr.pop_retryable(), [])
            # Advance mtime to simulate solver update
            import os
            st = sp.stat()
            os.utime(sp, (st.st_atime + 10, st.st_mtime + 10))
            self.assertEqual(tr.pop_retryable(), ["L-meta-999"])

            cfg = load_config(tdp)
            rows = [{"id": f"L-meta-{i}", "title": f"Wave X {i}"} for i in range(5)]
            qp = record_zeroday_wave(cfg, "deadbeef", rows, "no_solver_verified")
            self.assertIsNotNone(qp)
            self.assertTrue(qp.is_file())
            entry = json.loads(qp.read_text(encoding="utf-8").strip())
            self.assertEqual(entry["wave_hash"], "deadbeef")
            self.assertEqual(entry["count"], 5)

    def test_fleet_health_skips_down_node_during_cooldown(self) -> None:
        from zama_core.fleet import FleetHealth, FleetNode
        local = FleetNode("local", "local", weight=1)
        remote = FleetNode("pod", "root@pod", weight=10)
        fh = FleetHealth(cooldown_s=60.0)
        fh.mark_down(remote, now=100.0)
        chosen = fh.select_healthy_node([local, remote], "L-meta-125881", now=110.0)
        self.assertEqual(chosen.name, "local")
        self.assertTrue(fh.is_healthy(remote, now=161.0))


class TestShippingOnboardingPreflight(unittest.TestCase):
    def test_ship_fails_fast_when_pnp_repo_missing(self) -> None:
        import os, subprocess
        with tempfile.TemporaryDirectory() as td:
            env = os.environ.copy()
            env["PNP_REPO"] = str(Path(td) / "nonexistent-pequalnp")
            env["PNP_HANDLE"] = ""
            proc = subprocess.run(
                [sys.executable, str(ROOT / "zama"), "shipping", "--snapshot"],
                cwd=str(ROOT),
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 1)
            self.assertIn("PNP_REPO not found", proc.stderr)
            self.assertIn("./zama init", proc.stderr)

    def test_ship_submit_requires_pnp_handle(self) -> None:
        import os, subprocess
        with tempfile.TemporaryDirectory() as td:
            fake_repo = Path(td) / "pequalnp"
            (fake_repo / "tools").mkdir(parents=True)
            (fake_repo / "tools" / "pnp.sh").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            env = os.environ.copy()
            env["PNP_REPO"] = str(fake_repo)
            env["PNP_HANDLE"] = ""
            proc = subprocess.run(
                [sys.executable, str(ROOT / "zama"), "shipping", "--submit", "--snapshot"],
                cwd=str(ROOT),
                env=env,
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 1)
            self.assertIn("PNP_HANDLE", proc.stderr)

    def test_build_missing_only_compiles_absent_targets(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            s1 = tdp / "s_built"
            s2 = tdp / "s_missing"
            s1.mkdir()
            s2.mkdir()
            (s1 / "bin1").write_text("ok", encoding="utf-8")
            (s1 / "solver.json").write_text(json.dumps({
                "name": "s_built",
                "match_regex": "never",
                "command": ["python3", "solve.py"],
                "build": ["false", "-o", "bin1"],
            }), encoding="utf-8")
            (s2 / "solver.json").write_text(json.dumps({
                "name": "s_missing",
                "match_regex": "never",
                "command": ["python3", "solve.py"],
                "build": [sys.executable, "-c", "import pathlib; pathlib.Path('bin2').write_text('ok')", "-o", "bin2"],
            }), encoding="utf-8")
            reg = SolverRegistry(tdp)
            res = reg.build_missing()
            self.assertEqual(len(res), 1)
            self.assertEqual(res[0][0], "s_missing")
            self.assertTrue(res[0][1])
            self.assertTrue((s2 / "bin2").is_file())


class TestActiveBugFixes(unittest.TestCase):
    def test_already_solved_retries_verified_when_submit_enabled(self) -> None:
        from zama_core.race import _already_solved_units

        with tempfile.TemporaryDirectory() as td:
            led = Ledger(Path(td) / "led.sqlite")
            led.record(Receipt("L-u-1", "fam", "h1", "s", "deterministic", "verified", 0, 1.0))
            led.record(Receipt("L-u-2", "fam", "h2", "s", "deterministic", "submitted", 0, 1.0))
            led.record(Receipt("L-u-3", "fam", "h3", "s", "deterministic", "pr_exists", 0, 1.0))
            self.assertEqual(_already_solved_units(led, submit=False), {"L-u-1", "L-u-2", "L-u-3"})
            self.assertEqual(_already_solved_units(led, submit=True), {"L-u-2", "L-u-3"})
            led.close()

    def test_ledger_clear_failures_unblocks_retry(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            led = Ledger(Path(td) / "led.sqlite")
            led.record(Receipt("L-u-9", "fam", "h9", "value6", "deterministic", "solver_fail", None, 0.5, failure_reason="timeout"))
            self.assertTrue(led.has_failed("h9", "value6"))
            removed = led.clear_failures("value6", ["L-u-9"])
            self.assertEqual(removed, 1)
            self.assertFalse(led.has_failed("h9", "value6"))
            led.close()

    def test_run_race_once_no_nameerror(self) -> None:
        from zama_core.race import run_race
        import os

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            fake_repo = tdp / "pequalnp"
            (fake_repo / "tools").mkdir(parents=True)
            (fake_repo / "tools" / "pnp.sh").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            board = tdp / "board.json"
            board.write_text("[]", encoding="utf-8")
            old = {k: os.environ.get(k) for k in ("PNP_REPO", "ZAMA_LEDGER", "ZAMA_RUNS_DIR")}
            try:
                os.environ["PNP_REPO"] = str(fake_repo)
                os.environ["ZAMA_LEDGER"] = str(tdp / "led.sqlite")
                os.environ["ZAMA_RUNS_DIR"] = str(tdp / "runs")
                cfg = load_config(ROOT)
                rc = run_race(cfg, once=True, board_source=str(board), skip_claimed=False)
                self.assertEqual(rc, 0)
            finally:
                for k, v in old.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v

    def test_guard_lean_processes_respects_scope_substr(self) -> None:
        from unittest.mock import patch

        fake_ps = (
            "  101 9500000 06:00 /Users/x/.elan/bin/lean /Users/x/pnp-slots/s3/proof.lean\n"
            "  202 9500000 06:00 /Users/x/.elan/bin/lean /Users/x/Zama/runs/L-meta-1/p.lean\n"
        )
        with patch("zama_core.watch.subprocess.check_output", return_value=fake_ps):
            flagged = guard_lean_processes(
                max_rss_mb=8192,
                max_secs=300,
                dry_run=True,
                scope_substr="/Users/x/Zama/runs",
            )
        self.assertEqual([pid for pid, _ in flagged], [202])

    def test_autoprobe_miss_records_zeroday_queue(self) -> None:
        from zama_core.autoprobe import run_autoprobe
        import os

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            board = tdp / "board.json"
            rows = [{"id": f"L-zd-{i}", "title": f"Unmatched alien circuit {i}"} for i in range(5)]
            board.write_text(json.dumps(rows), encoding="utf-8")
            old = {k: os.environ.get(k) for k in ("PNP_REPO", "ZAMA_LEDGER", "ZAMA_RUNS_DIR", "ZAMA_ZERODAY_HOOK")}
            try:
                os.environ["PNP_REPO"] = str(tdp / "missing_repo")
                os.environ["ZAMA_LEDGER"] = str(tdp / "led.sqlite")
                os.environ["ZAMA_RUNS_DIR"] = str(tdp / "runs")
                os.environ["ZAMA_ZERODAY_HOOK"] = ""
                cfg = load_config(ROOT)
                rc = run_autoprobe(cfg, board_source=str(board), min_open=2, once=True)
                self.assertEqual(rc, 0)
                qpath = tdp / "runs" / "zeroday_queue.jsonl"
                self.assertTrue(qpath.is_file())
                rec = json.loads(qpath.read_text(encoding="utf-8").strip())
                self.assertEqual(rec["count"], 5)
            finally:
                for k, v in old.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v


class TestAutonomousFramework(unittest.TestCase):
    def test_sqlite_wal_explicit_tables_and_tui_direct_read(self) -> None:
        import os

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            led = Ledger(tdp / "ledger.sqlite")
            mode = led._conn.execute("PRAGMA journal_mode").fetchone()[0]
            self.assertEqual(str(mode).lower(), "wal")

            lp = tdp / "proof.lean"
            lp.write_text("import Mathlib\n", encoding="utf-8")
            led.upsert_unit("L-wal-1", state="VERIFYING", solver="value6", lean_path=str(lp), worker="l1", detail="1200 B")
            led.upsert_unit("L-wal-2", state="VERIFIED_PENDING_SUBMIT", solver="value6", lean_path=str(lp), worker="s1", detail="retry")
            led.upsert_wave("w123", state="ZERODAY", signature="Alien <N>", open_count=7, sample_id="L-a-1")
            led.upsert_node("air", "angel@air", healthy=False, down_until=9999999999.0, last_error="timeout")

            self.assertEqual([u["unit_id"] for u in led.active_units()], ["L-wal-1"])
            self.assertEqual([u["unit_id"] for u in led.pending_submit_units()], ["L-wal-2"])
            self.assertEqual(len(led.list_waves("ZERODAY")), 1)
            self.assertEqual(led.list_nodes()[0]["healthy"], 0)
            led.close()

            old = {k: os.environ.get(k) for k in ("ZAMA_LEDGER", "ZAMA_RUNS_DIR")}
            try:
                os.environ["ZAMA_LEDGER"] = str(tdp / "ledger.sqlite")
                os.environ["ZAMA_RUNS_DIR"] = str(tdp / "runs")
                snap = render_snapshot_text(load_config(ROOT))
                self.assertIn("L-wal-1", snap)
                self.assertIn("checking", snap)
            finally:
                for k, v in old.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v

    def test_supervisor_flock_single_instance(self) -> None:
        from zama_core.watch import Supervisor, is_supervisor_running
        import os

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            old = os.environ.get("ZAMA_RUNS_DIR")
            try:
                os.environ["ZAMA_RUNS_DIR"] = str(tdp / "runs")
                cfg = load_config(ROOT)
                s1 = Supervisor(cfg)
                s2 = Supervisor(cfg)
                self.assertFalse(is_supervisor_running(cfg))
                self.assertTrue(s1.acquire_lock())
                self.assertTrue(is_supervisor_running(cfg))
                self.assertFalse(s2.acquire_lock())
                s1.release_lock()
                self.assertFalse(is_supervisor_running(cfg))
                self.assertTrue(s2.acquire_lock())
                s2.release_lock()
            finally:
                if old is None:
                    os.environ.pop("ZAMA_RUNS_DIR", None)
                else:
                    os.environ["ZAMA_RUNS_DIR"] = old

    def test_remote_solver_single_multiplexed_ssh_call(self) -> None:
        import base64
        from unittest.mock import patch
        from zama_core.fleet import FleetNode, run_remote_solver

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            row_p = tdp / "L-meta-1.row.json"
            row_p.write_text('{"id": "L-meta-1"}', encoding="utf-8")
            lean_bytes = b"import Mathlib\ntheorem t : True := trivial\n"
            fake_out = json.dumps({
                "ok": True,
                "name": "L_meta_1.lean",
                "b64": base64.b64encode(lean_bytes).decode("ascii"),
                "stdout": "OK L_meta_1.lean\n",
                "stderr": "",
            })

            class _Proc:
                returncode = 0
                stdout = fake_out
                stderr = ""

            node = FleetNode("air", "angel@air", weight=4)
            with patch("zama_core.fleet.subprocess.run", return_value=_Proc()) as mock_run:
                res = run_remote_solver(node, "value6", row_p, tdp / "out", 30)
                self.assertEqual(mock_run.call_count, 1)
                self.assertIsNotNone(res)
                assert res is not None and res.lean_path is not None
                self.assertTrue(res.ok)
                self.assertEqual(res.lean_path.read_bytes(), lean_bytes)

    def test_decoupled_race_pipeline_end_to_end(self) -> None:
        from unittest.mock import patch
        from zama_core.race import run_race
        import os

        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            fake_repo = tdp / "pequalnp"
            (fake_repo / "tools").mkdir(parents=True)
            (fake_repo / "tools" / "pnp.sh").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            fixture = json.loads((ROOT / "tests" / "fixtures" / "sample_notcover6.json").read_text(encoding="utf-8"))
            board = tdp / "board.json"
            board.write_text(json.dumps({"units": [fixture]}), encoding="utf-8")
            old = {k: os.environ.get(k) for k in ("PNP_REPO", "ZAMA_LEDGER", "ZAMA_RUNS_DIR")}
            try:
                os.environ["PNP_REPO"] = str(fake_repo)
                os.environ["ZAMA_LEDGER"] = str(tdp / "led.sqlite")
                os.environ["ZAMA_RUNS_DIR"] = str(tdp / "runs")
                cfg = load_config(ROOT)
                with patch("zama_core.upstream.UpstreamBridge.check_standalone_lean", return_value=CommandResult(0, "", "", 0.05)):
                    rc = run_race(cfg, workers=2, lean_slots=1, once=True, board_source=str(board), skip_claimed=False)
                self.assertEqual(rc, 0)
                led = Ledger(cfg.ledger_path)
                try:
                    u = led.get_unit("L-fixture-1")
                    self.assertIsNotNone(u)
                    assert u is not None
                    self.assertEqual(u["state"], "VERIFIED")
                    self.assertEqual(u["solver"], "notcover6")
                finally:
                    led.close()
            finally:
                for k, v in old.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v

    def test_crash_recovery_and_async_lease_reuse(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            led = Ledger(tdp / "led.sqlite")
            lp = tdp / "p.lean"
            lp.write_text("import Mathlib\n", encoding="utf-8")
            led.upsert_unit("L-c-1", state="VERIFYING", solver="value6", lean_path=str(lp))
            led.upsert_unit("L-c-2", state="SUBMITTING", solver="value6", lean_path=str(lp))
            rec = led.recover_stale_units()
            self.assertEqual(rec, {"submit_recovered": 1, "active_recovered": 1})
            self.assertEqual(led.get_unit("L-c-1")["state"], "STALE_CLEARED")
            self.assertEqual(led.get_unit("L-c-2")["state"], "VERIFIED_PENDING_SUBMIT")
            self.assertEqual([u["unit_id"] for u in led.pending_submit_units()], ["L-c-2"])
            led.close()

            # Async lease reuse: when .pnp/held/<uid>.json exists, submit_ahead skips `next --proof-of`
            fake_repo = tdp / "repo"
            held = fake_repo / ".pnp" / "held"
            held.mkdir(parents=True)
            (held / "L-meta-55.json").write_text("{}", encoding="utf-8")
            bridge = UpstreamBridge(fake_repo)
            cmds: list[list[str]] = []
            bridge._run = lambda args, timeout_s=300: (cmds.append(args), CommandResult(0, "PR opened", "", 0.02))[1]  # type: ignore[method-assign]
            res = bridge.submit_ahead("L-meta-55", lp)
            self.assertEqual(res.rc, 0)
            self.assertEqual(len(cmds), 1)
            self.assertEqual(cmds[0][:2], ["submit", "L-meta-55"])

    def test_stop_supervisor_when_idle(self) -> None:
        from zama_core.watch import stop_supervisor
        import os

        with tempfile.TemporaryDirectory() as td:
            old = os.environ.get("ZAMA_RUNS_DIR")
            try:
                os.environ["ZAMA_RUNS_DIR"] = str(Path(td) / "runs")
                ok, msg = stop_supervisor(load_config(ROOT))
                self.assertFalse(ok)
                self.assertIn("not running", msg)
            finally:
                if old is None:
                    os.environ.pop("ZAMA_RUNS_DIR", None)
                else:
                    os.environ["ZAMA_RUNS_DIR"] = old


class TestSolverGateCLI(unittest.TestCase):
    """`./zama test-solver` must pass a good fixture and FAIL a mismatched statement (tuple-truthiness regression)."""

    def _run(self, row_path: Path) -> "subprocess.CompletedProcess[str]":
        import subprocess
        return subprocess.run([sys.executable, str(ROOT / "zama"), "test-solver", "notcover6", "--row", str(row_path), "--no-lean"],
                              capture_output=True, text=True, timeout=60)

    def test_good_fixture_passes(self) -> None:
        p = self._run(ROOT / "tests" / "fixtures" / "sample_notcover6.json")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("statement & imports match", p.stdout)

    def test_verify_statement_mismatch_fails(self) -> None:
        import subprocess
        with tempfile.TemporaryDirectory() as td:
            lean = Path(td) / "P_bad.lean"
            lean.write_text("theorem PEqualNP.Outside.bad : True := trivial\n", encoding="utf-8")
            p = subprocess.run([sys.executable, str(ROOT / "zama"), "verify", "L-fixture-1", str(lean),
                                "--row", str(ROOT / "tests" / "fixtures" / "sample_notcover6.json")],
                               capture_output=True, text=True, timeout=60)
        self.assertNotEqual(p.returncode, 0, p.stdout)
        self.assertIn("statement mismatch", p.stdout)

    def test_2026_12_03_parity_solvers_registered_and_match_titles(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        by_name = {s.name: s for s in reg.solvers}
        expected = [
            ("misref8", "Eight-vertex 0-1 1-2 2-3: MIS partial function needs more than 3 monotone ANDs"),
            ("mis8cube", "Eight-vertex 0-1 1-2 2-3: MIS partial function needs more than 3 monotone ANDs"),
            ("miskill", "Eight-vertex 0-1 1-2 2-3: MIS partial function needs more than 3 monotone ANDs"),
            ("misrup", "Eight-vertex 0-1 1-2 2-3: MIS partial function needs more than 3 monotone ANDs"),
            ("misub", "Eight-vertex 0-1 1-2 2-3: MIS partial function has a monotone circuit with at most 3 ANDs"),
            ("twonot", "Six-input table 123456 requires at least two NOT gates"),
            ("c4eng", "Ten-vertex C4-free 0-1 1-2 2-3: fan-in-two AND/OR/NOT circuit needs at least 15 gates"),
            ("foud6lb", "Fourteen gates are necessary to read six-by-six table 123456 with one NOT allowed"),
        ]
        for name, title in expected:
            self.assertIn(name, by_name, f"Missing solver {name}")
            matches = [s.name for s in reg.match({"id": "L-test-1", "title": title})]
            self.assertIn(name, matches, f"Solver {name} did not match {title!r} (matched={matches})")

if __name__ == "__main__":
    unittest.main()
