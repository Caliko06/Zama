"""Tests for heavy milestone mode, REST PR dedup, symlink-safe LEAN_PATH, remote Lean, and `ship-proof`."""
from __future__ import annotations

import argparse
import importlib.machinery
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zama_core.autoprobe import check_imports_ok, check_statement_match, is_value_row
from zama_core.config import load_config
from zama_core.fleet import (
    _REMOTE_CHECK_LEAN_PY,
    _REMOTE_EXEC_PY,
    _REMOTE_LEAN_ENV_CACHE,
    FleetNode,
    check_remote_lean,
    resolve_remote_lean_env,
    run_remote_cmd,
)
from zama_core.race import _DESK_RAW, run_race
from zama_core.registry import SolverSpec
from zama_core.triage import run_triage_once
from zama_core.upstream import (
    CommandResult,
    UpstreamBridge,
    _olean_overlay_dir,
    check_exact_statement,
    check_open_pr_for_unit_github,
    fetch_open_pr_units_rest,
    prelint_lean,
    strip_lean_comments,
)


def _load_zama_cli():
    loader = importlib.machinery.SourceFileLoader("zama_cli_mod", str(ROOT / "zama"))
    spec = importlib.util.spec_from_loader("zama_cli_mod", loader)
    mod = importlib.util.module_from_spec(spec)
    loader.exec_module(mod)
    return mod


class TestHeavyAndRemoteLean(unittest.TestCase):
    def test_prelint_rejects_axiom_in_comments_sorry_native_decide_and_oversize(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            p_ax = tdp / "ax_comment.lean"
            p_ax.write_text("import Mathlib\n-- do not use axiom here\ntheorem t : True := trivial\n", encoding="utf-8")
            r_ax = prelint_lean(p_ax)
            self.assertFalse(r_ax.ok)
            self.assertIn("axiom", "\n".join(r_ax.errors))

            p_nd = tdp / "nd.lean"
            p_nd.write_text("import Mathlib\n-- native_decide\ntheorem t : True := by sorry\n", encoding="utf-8")
            r_nd = prelint_lean(p_nd)
            self.assertFalse(r_nd.ok)
            joined = "\n".join(r_nd.errors)
            self.assertIn("native_decide", joined)
            self.assertIn("sorry", joined)

            p_big = tdp / "big.lean"
            p_big.write_text("import Mathlib\n" + ("-- pad\n" * 90000), encoding="utf-8")
            r_big = prelint_lean(p_big)
            self.assertFalse(r_big.ok)
            self.assertIn("512 KiB", "\n".join(r_big.errors))

            cleaned = strip_lean_comments("-- comment line\nimport Mathlib\n  -- indented\ntheorem a : True := trivial\n")
            self.assertEqual(cleaned, "import Mathlib\ntheorem a : True := trivial\n")

    def test_fetch_open_pr_units_rest_paginated(self) -> None:
        page1 = [{"title": f"feat: solve L-meta-{1000 + i}"} for i in range(100)]
        page2 = [{"title": "feat: solve L-pcx-121"}, {"title": "solve L-clb-185"}]
        calls: list[list[str]] = []

        def fake_run(cmd, **_kwargs):
            calls.append(cmd)
            if cmd[-1].endswith("&page=1"):
                return subprocess.CompletedProcess(cmd, 0, json.dumps(page1), "")
            if cmd[-1].endswith("&page=2"):
                return subprocess.CompletedProcess(cmd, 0, json.dumps(page2), "")
            return subprocess.CompletedProcess(cmd, 0, "[]", "")

        with mock.patch("zama_core.upstream.subprocess.run", side_effect=fake_run):
            units = fetch_open_pr_units_rest(max_pages=5)

        self.assertEqual(len(calls), 2)
        self.assertIn("L-meta-1000", units)
        self.assertIn("L-meta-1099", units)
        self.assertIn("L-pcx-121", units)
        self.assertIn("L-clb-185", units)

    def test_run_race_heavy_filters_and_sorts_points_desc(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            pnp_repo = base / "pnp"
            (pnp_repo / "tools").mkdir(parents=True)
            (pnp_repo / "tools" / "pnp.sh").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            (pnp_repo / "tools" / "pnp.sh").chmod(0o755)
            (pnp_repo / "lean" / "PEqualNP").mkdir(parents=True)

            board_path = base / "board.json"
            board_path.write_text(
                json.dumps([
                    {"id": "L-lib-1", "title": "low pts", "points": 30, "offerable": True},
                    {"id": "L-meta-2", "title": "med heavy", "points": 11000, "offerable": True},
                    {"id": "L-meta-3", "title": "top heavy", "points": 14400, "offerable": True},
                ]),
                encoding="utf-8",
            )

            cfg = load_config(ROOT)
            cfg = cfg.__class__(**{**cfg.__dict__, "pnp_repo": pnp_repo, "ledger_path": base / "l.sqlite", "runs_dir": base / "runs"})

            spec = SolverSpec(
                name="stub",
                family="test",
                description="stub",
                match_regex=".",
                command=["python3", "-c", "pass"],
                build=[],
                directory=base,
                priority=50,
                timeout_s=10,
            )
            seen_order: list[str] = []

            def fake_run(self, sp, row_path, out_dir):
                row = json.loads(row_path.read_text(encoding="utf-8"))
                seen_order.append(row["id"])
                from zama_core.registry import SolveResult
                return SolveResult(False, sp.name, None, 0.01, "", "stop")

            with (
                mock.patch("zama_core.race.SolverRegistry.reload", lambda self: setattr(self, "solvers", [spec])),
                mock.patch("zama_core.race.SolverRegistry.match", lambda self, row: [spec]),
                mock.patch("zama_core.race.SolverRegistry.run", fake_run),
            ):
                rc = run_race(cfg, workers=1, once=True, board_source=str(board_path), skip_claimed=False, heavy=True, min_points=10000)

            self.assertEqual(rc, 0)
            self.assertEqual(seen_order, ["L-meta-3", "L-meta-2"])

    def test_triage_heavy_filters_and_sorts_max_points_desc(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            board_path = base / "board.json"
            board_path.write_text(
                json.dumps([
                    {"id": "L-lib-10", "title": "small wave A", "points": 30, "offerable": True, "kind": "prove"},
                    {"id": "L-meta-20", "title": "heavy wave B 123", "points": 11500, "offerable": True, "kind": "prove"},
                    {"id": "L-meta-30", "title": "heavy wave C 999", "points": 14400, "offerable": False, "kind": "value"},
                ]),
                encoding="utf-8",
            )
            cfg = load_config(ROOT)
            cfg = cfg.__class__(**{**cfg.__dict__, "runs_dir": base / "runs"})
            (base / "runs").mkdir(parents=True, exist_ok=True)
            (base / "runs" / "waves.txt").write_text("BALANCED_RADAR\n", encoding="utf-8")
            (base / "runs" / "waves.json").write_text('{"balanced": true}\n', encoding="utf-8")

            with (
                mock.patch("zama_core.triage.SolverRegistry.match", return_value=[]),
                mock.patch("zama_core.triage.fetch_claimed_units_cached", return_value=set()),
            ):
                summary = run_triage_once(cfg, board_source=str(board_path), fetch_templates=False, heavy=True, min_points=10000)

            self.assertEqual(summary["uncovered_waves"], 2)
            self.assertEqual([w["sample_id"] for w in summary["waves"]], ["L-meta-30", "L-meta-20"])
            self.assertIn("MAXP", (base / "runs" / "waves_heavy.txt").read_text(encoding="utf-8"))
            self.assertTrue((base / "runs" / "waves_heavy.json").is_file())
            self.assertEqual((base / "runs" / "waves.txt").read_text(encoding="utf-8"), "BALANCED_RADAR\n")
            self.assertEqual((base / "runs" / "waves.json").read_text(encoding="utf-8"), '{"balanced": true}\n')

    def test_resolve_lean_env_symlink_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            lean_dir = base / "repo" / "lean"
            (lean_dir / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            real_pkgs = base / "shared_pkgs"
            (real_pkgs / "mathlib" / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            (lean_dir / ".lake" / "packages").symlink_to(real_pkgs)

            tc_root = base / "toolchain"
            (tc_root / "bin").mkdir(parents=True)
            (tc_root / "lib" / "lean").mkdir(parents=True)
            fake_lean = tc_root / "bin" / "lean"
            fake_lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            fake_lean.chmod(0o755)

            bridge = UpstreamBridge(base / "repo")

            def fake_run(cmd, **_kwargs):
                if cmd[0] == "lake":
                    return subprocess.CompletedProcess(cmd, 17, "", "error: already exists")
                if cmd[:2] == ["elan", "which"]:
                    return subprocess.CompletedProcess(cmd, 0, str(fake_lean) + "\n", "")
                return subprocess.CompletedProcess(cmd, 1, "", "")

            with mock.patch("zama_core.upstream.subprocess.run", side_effect=fake_run):
                res = bridge._resolve_lean_env(lean_dir)

            self.assertIsNotNone(res)
            resolved_bin, env = res
            self.assertEqual(resolved_bin, str(fake_lean))
            lp = env["LEAN_PATH"]
            self.assertIn(str((lean_dir / ".lake" / "build" / "lib" / "lean").resolve()), lp)
            self.assertIn(str((real_pkgs / "mathlib" / ".lake" / "build" / "lib" / "lean")), lp)
            self.assertIn(str((tc_root / "lib" / "lean").resolve()), lp)

    def test_remote_lean_command_and_timeout(self) -> None:
        _REMOTE_LEAN_ENV_CACHE.clear()
        node = FleetNode("air", "user@example.invalid", weight=2)
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "L_meta_test.lean"
            lp.write_text("import Mathlib\ntheorem t : True := trivial\n", encoding="utf-8")

            seen_cmds: list[list[str]] = []

            def fake_run(cmd, **_kwargs):
                seen_cmds.append(cmd)
                if "mktemp" in cmd[-1]:
                    raise subprocess.TimeoutExpired(cmd, 10)
                return subprocess.CompletedProcess(cmd, 0, "/home/u/.elan/bin/lean\n/home/u/pnp/lean/.lake/build/lib/lean\n", "")

            with mock.patch("zama_core.fleet.subprocess.run", side_effect=fake_run):
                env_pair = resolve_remote_lean_env(node, "~/pnp-cal")
                self.assertEqual(env_pair, ("/home/u/.elan/bin/lean", "/home/u/pnp/lean/.lake/build/lib/lean"))
                res = check_remote_lean(node, "~/pnp-cal", lp, mem_mb=4500, timeout_s=10)

            self.assertEqual(res.rc, 124)
            self.assertIn("remote lean timeout", res.stderr)
            self.assertIn("$HOME/.elan/bin", seen_cmds[0][-1])
            self.assertIn("mktemp -d /tmp/zama_chk_XXXXXX", seen_cmds[1][-1])
            self.assertIn("LEAN_PATH=/home/u/pnp/lean/.lake/build/lib/lean", seen_cmds[1][-1])
            self.assertIn(" 4500 ", seen_cmds[1][-1])
            self.assertIn("pkill -KILL -f", seen_cmds[2][-1])
            self.assertIn("start_new_session=True", _REMOTE_CHECK_LEAN_PY)
            self.assertIn("os.killpg", _REMOTE_CHECK_LEAN_PY)
            self.assertIn("{run_tag}.tmp.olean", _REMOTE_CHECK_LEAN_PY)

    def test_run_remote_cmd_path_and_timeout_cleanup(self) -> None:
        node = FleetNode("air", "user@example.invalid", weight=2)
        seen: list[list[str]] = []

        def fake_run(cmd, **_kwargs):
            seen.append(cmd)
            if len(seen) == 1:
                raise subprocess.TimeoutExpired(cmd, 5)
            return subprocess.CompletedProcess(cmd, 0, "", "")

        with mock.patch("zama_core.fleet.subprocess.run", side_effect=fake_run):
            res = run_remote_cmd(node, "kissat --version", timeout_s=5)
        self.assertEqual(res.rc, 124)
        self.assertIn("pkill -KILL -f", seen[1][-1])
        self.assertIn("{home}/bin", _REMOTE_EXEC_PY)
        self.assertIn("os.killpg", _REMOTE_EXEC_PY)

    def test_resolve_remote_lean_env_quotes_special_chars(self) -> None:
        _REMOTE_LEAN_ENV_CACHE.clear()
        node = FleetNode("air", "user@example.invalid", weight=2)
        seen: list[list[str]] = []

        def fake_run(cmd, **_kwargs):
            seen.append(cmd)
            return subprocess.CompletedProcess(cmd, 0, "/home/u/.elan/bin/lean\n/home/u/lp\n", "")

        with mock.patch("zama_core.fleet.subprocess.run", side_effect=fake_run):
            res = resolve_remote_lean_env(node, '~/dir$bad`x`"q')

        self.assertEqual(res, ("/home/u/.elan/bin/lean", "/home/u/lp"))
        self.assertIn('"$HOME/"\'dir$bad`x`"q/lean\'', seen[0][-1])

    def test_cli_ship_proof_dry_run(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            pnp_repo = base / "pnp"
            (pnp_repo / "tools").mkdir(parents=True)
            (pnp_repo / "tools" / "pnp.sh").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            (pnp_repo / "tools" / "pnp.sh").chmod(0o755)
            (pnp_repo / "lean" / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            (pnp_repo / "lean" / "PEqualNP").mkdir(parents=True)

            bin_dir = base / "bin"
            bin_dir.mkdir()
            fake_lean = bin_dir / "lean"
            fake_lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            fake_lean.chmod(0o755)
            fake_lake = bin_dir / "lake"
            fake_lake.write_text(f"#!/bin/sh\necho '{fake_lean}'\necho '{pnp_repo / 'lean' / '.lake' / 'build' / 'lib' / 'lean'}'\n", encoding="utf-8")
            fake_lake.chmod(0o755)

            lean_file = base / "L_meta_999999.lean"
            lean_file.write_text("import PEqualNP.Defs\n-- strip this comment\ntheorem PEqualNP.Outside.L_meta_999999 : True := trivial\n", encoding="utf-8")
            row_file = base / "row.json"
            row_file.write_text(json.dumps({
                "id": "L-meta-999999",
                "module": "PEqualNP.Outside.L_meta_999999",
                "imports": ["PEqualNP.Defs"],
                "statement": "True",
                "points": 14400,
            }), encoding="utf-8")

            env = dict(os.environ)
            env["PNP_REPO"] = str(pnp_repo)
            env["PATH"] = f"{bin_dir}:{env.get('PATH', '')}"
            try:
                proc = subprocess.run(
                    [sys.executable, str(ROOT / "zama"), "ship-proof", "L-meta-999999", str(lean_file), "--row", str(row_file), "--dry-run"],
                    cwd=str(ROOT),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=30,
                )
                self.assertEqual(proc.returncode, 0, f"stdout={proc.stdout}\nstderr={proc.stderr}")
                self.assertIn("DRY_RUN_VERIFIED", proc.stdout)
                self.assertIn("14400", proc.stdout)
            finally:
                shutil.rmtree(_olean_overlay_dir(pnp_repo / "lean"), ignore_errors=True)

    def test_ensure_library_oleans_topological_and_skips_built(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            lean_dir = base / "repo" / "lean"
            build_root = lean_dir / ".lake" / "build" / "lib" / "lean"
            (lean_dir / "PEqualNP" / "Library" / "Helpers").mkdir(parents=True)
            (lean_dir / "PEqualNP" / "Defs").mkdir(parents=True)
            (build_root / "PEqualNP" / "Defs").mkdir(parents=True)

            # Already-built dependency should be skipped
            (lean_dir / "PEqualNP" / "Defs" / "Prebuilt.lean").write_text("", encoding="utf-8")
            (build_root / "PEqualNP" / "Defs" / "Prebuilt.olean").write_text("ok", encoding="utf-8")

            # Transitive chain: PromiseColTree -> PromiseCol -> Replay -> Prebuilt
            (lean_dir / "PEqualNP" / "Library" / "Helpers" / "Replay.lean").write_text(
                "import PEqualNP.Defs.Prebuilt\n", encoding="utf-8"
            )
            (lean_dir / "PEqualNP" / "Library" / "Helpers" / "PromiseCol.lean").write_text(
                "import PEqualNP.Library.Helpers.Replay\n", encoding="utf-8"
            )
            (lean_dir / "PEqualNP" / "Library" / "Helpers" / "PromiseColTree.lean").write_text(
                "import PEqualNP.Library.Helpers.PromiseCol\n", encoding="utf-8"
            )

            bridge = UpstreamBridge(base / "repo")
            built_order: list[str] = []

            def fake_run(cmd, **_kwargs):
                out_idx = cmd.index("-o") + 1
                olean_p = Path(cmd[out_idx])
                olean_p.parent.mkdir(parents=True, exist_ok=True)
                olean_p.write_text("compiled", encoding="utf-8")
                built_order.append(Path(cmd[-1]).stem)
                return subprocess.CompletedProcess(cmd, 0, "", "")

            with mock.patch("zama_core.upstream.subprocess.run", side_effect=fake_run):
                err = bridge._ensure_library_oleans(
                    lean_dir,
                    "/usr/bin/lean",
                    {"LEAN_PATH": str(build_root)},
                    "import PEqualNP.Library.Helpers.PromiseColTree\n",
                )

            self.assertIsNone(err)
            self.assertEqual(built_order, ["Replay", "PromiseCol", "PromiseColTree"])
            overlay_root = _olean_overlay_dir(lean_dir)
            try:
                self.assertTrue((overlay_root / "PEqualNP" / "Library" / "Helpers" / "PromiseColTree.olean").is_file())
            finally:
                shutil.rmtree(overlay_root, ignore_errors=True)

    def test_broken_build_symlink_overlay_and_mtime_rebuild(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            lean_dir = base / "repo" / "lean"
            (lean_dir / "PEqualNP" / "Library" / "Helpers").mkdir(parents=True)
            (lean_dir / ".lake").mkdir(parents=True)
            # Broken symlink pointing to removed directory (must NEVER crash with FileExistsError)
            (lean_dir / ".lake" / "build").symlink_to(base / "deleted_repo" / ".lake" / "build")

            src = lean_dir / "PEqualNP" / "Library" / "Helpers" / "Demo.lean"
            src.write_text("-- demo\n", encoding="utf-8")

            bridge = UpstreamBridge(base / "repo")
            overlay_root = _olean_overlay_dir(lean_dir)
            shutil.rmtree(overlay_root, ignore_errors=True)
            compiled: list[str] = []

            def fake_run(cmd, **_kwargs):
                out_p = Path(cmd[cmd.index("-o") + 1])
                out_p.parent.mkdir(parents=True, exist_ok=True)
                out_p.write_text("compiled", encoding="utf-8")
                compiled.append(Path(cmd[-1]).stem)
                return subprocess.CompletedProcess(cmd, 0, "", "")

            try:
                with mock.patch("zama_core.upstream.subprocess.run", side_effect=fake_run):
                    err1 = bridge._ensure_library_oleans(
                        lean_dir, "/usr/bin/lean", {"LEAN_PATH": ""}, "import PEqualNP.Library.Helpers.Demo\n"
                    )
                    err2 = bridge._ensure_library_oleans(
                        lean_dir, "/usr/bin/lean", {"LEAN_PATH": ""}, "import PEqualNP.Library.Helpers.Demo\n"
                    )
                    self.assertIsNone(err1)
                    self.assertIsNone(err2)
                    self.assertEqual(compiled, ["Demo"])  # second pass sees fresh overlay .olean

                    # Bump .lean mtime strictly ahead of cached .olean -> must rebuild
                    now = time.time() + 20.0
                    os.utime(src, (now, now))
                    err3 = bridge._ensure_library_oleans(
                        lean_dir, "/usr/bin/lean", {"LEAN_PATH": ""}, "import PEqualNP.Library.Helpers.Demo\n"
                    )
                    self.assertIsNone(err3)
                    self.assertEqual(compiled, ["Demo", "Demo"])
            finally:
                shutil.rmtree(overlay_root, ignore_errors=True)

    def test_check_open_pr_for_unit_github_states(self) -> None:
        ok_open = lambda *_a, **_kw: subprocess.CompletedProcess(
            [], 0, json.dumps({"items": [{"number": 42, "state": "open", "title": "Prove L-meta-9341"}]}), ""
        )
        has_pr, msg = check_open_pr_for_unit_github("L-meta-9341", run_fn=ok_open)
        self.assertTrue(has_pr)
        self.assertIn("#42", msg)

        ok_none = lambda *_a, **_kw: subprocess.CompletedProcess([], 0, json.dumps({"items": []}), "")
        has_none, _ = check_open_pr_for_unit_github("L-meta-9341", run_fn=ok_none)
        self.assertIs(has_none, False)

        fail_cli = lambda *_a, **_kw: subprocess.CompletedProcess([], 1, "", "rate limit")
        has_err, emsg = check_open_pr_for_unit_github("L-meta-9341", run_fn=fail_cli)
        self.assertIsNone(has_err)
        self.assertIn("failed", emsg)

    def test_resolve_mode_flags_precedence(self) -> None:
        cli = _load_zama_cli()
        cfg_bal = load_config(ROOT)
        cfg_bal = cfg_bal.__class__(**{**cfg_bal.__dict__, "mode": "balanced", "min_points": 0})
        cfg_hvy = cfg_bal.__class__(**{**cfg_bal.__dict__, "mode": "heavy", "min_points": 10000})
        cfg_500 = cfg_bal.__class__(**{**cfg_bal.__dict__, "mode": "balanced", "min_points": 500})
        cfg_h15 = cfg_bal.__class__(**{**cfg_bal.__dict__, "mode": "heavy", "min_points": 15000})

        ns = lambda h=False, b=False, m=None: argparse.Namespace(heavy=h, balanced=b, min_points=m)
        self.assertEqual(cli._resolve_mode_flags(ns(h=True, m=0), cfg_hvy), (True, 0))
        self.assertEqual(cli._resolve_mode_flags(ns(b=True), cfg_hvy), (False, 0))
        self.assertEqual(cli._resolve_mode_flags(ns(h=True), cfg_500), (True, 10000))
        self.assertEqual(cli._resolve_mode_flags(ns(), cfg_500), (False, 500))
        self.assertEqual(cli._resolve_mode_flags(ns(h=True), cfg_h15), (True, 15000))

    def test_ship_proof_gates_fail_closed_skip_v_guard_and_mem_env(self) -> None:
        cli = _load_zama_cli()
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            pnp_repo = base / "pnp"
            (pnp_repo / "tools").mkdir(parents=True)
            (pnp_repo / "tools" / "pnp.sh").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            (pnp_repo / "tools" / "pnp.sh").chmod(0o755)
            (pnp_repo / "lean" / "PEqualNP").mkdir(parents=True)

            cfg = load_config(ROOT)
            cfg = cfg.__class__(**{**cfg.__dict__, "pnp_repo": pnp_repo, "runs_dir": base / "runs", "ledger_path": base / "l.sqlite"})

            lean_file = base / "P_meta_1.lean"
            lean_file.write_text("import PEqualNP.Defs\ntheorem PEqualNP.Outside.P_meta_1 : True := trivial\n", encoding="utf-8")
            v_file = base / "V_meta_1.lean"
            v_file.write_text("import PEqualNP.Defs\ntheorem PEqualNP.Outside.V_meta_1 : True := trivial\n", encoding="utf-8")
            stale_row = base / "stale.json"
            stale_row.write_text(json.dumps({"id": "L-meta-1", "imports": ["PEqualNP.Defs"], "statement": "True", "kind": "prove"}), encoding="utf-8")

            def make_args(lf: Path, *, dry_run: bool = False, k: int | None = None, row_p: str = "") -> argparse.Namespace:
                return argparse.Namespace(
                    unit_id="L-meta-1", lean_file=str(lf), k=k, remote_lean=False,
                    mem_mb=0, row=row_p, solver="manual", dry_run=dry_run, unleased=False,
                )

            open_gap = {"gaps": [{"id": "L-meta-1", "kind": "prove", "imports": ["PEqualNP.Defs"], "statement": "True", "points": 14400}]}

            with mock.patch.object(cli, "load_config", return_value=cfg):
                # 1. Fail-closed when /desk/row fails in live mode
                _DESK_RAW.clear()
                with mock.patch.object(cli, "fetch_unit_detail", return_value=None):
                    self.assertEqual(cli.cmd_ship_proof(make_args(lean_file)), 1)

                # 2. Checked unit in /desk/row returns EXIT_SKIP (2)
                _DESK_RAW["L-meta-1"] = {"gaps": [], "checked": [{"id": "L-meta-1"}]}
                with mock.patch.object(cli, "fetch_unit_detail", return_value={"gaps": [], "checked": [{"id": "L-meta-1"}]}):
                    self.assertEqual(cli.cmd_ship_proof(make_args(lean_file)), 2)

                # 3. Rule 11 V_* rejected even through temp copy
                _DESK_RAW["L-meta-1"] = open_gap
                with mock.patch.object(cli, "fetch_unit_detail", return_value=open_gap["gaps"][0]):
                    self.assertEqual(cli.cmd_ship_proof(make_args(v_file)), 1)

                # 4. Fail-closed when GitHub search fails in live mode
                _DESK_RAW["L-meta-1"] = open_gap
                with (
                    mock.patch.object(cli, "fetch_unit_detail", return_value=open_gap["gaps"][0]),
                    mock.patch.object(cli, "check_open_pr_for_unit_github", return_value=(None, "gh down")),
                ):
                    self.assertEqual(cli.cmd_ship_proof(make_args(lean_file)), 1)

                # 5. Open PR on GitHub returns EXIT_SKIP (2)
                _DESK_RAW["L-meta-1"] = open_gap
                with (
                    mock.patch.object(cli, "fetch_unit_detail", return_value=open_gap["gaps"][0]),
                    mock.patch.object(cli, "check_open_pr_for_unit_github", return_value=(True, "open PR #9")),
                ):
                    self.assertEqual(cli.cmd_ship_proof(make_args(lean_file)), 2)

                # 6. Authoritative fresh_row overrides stale --row statement
                changed_gap = {"gaps": [{"id": "L-meta-1", "kind": "prove", "imports": ["PEqualNP.Defs"], "statement": "HasCircuitSize 6 1 2"}]}
                _DESK_RAW["L-meta-1"] = changed_gap
                with mock.patch.object(cli, "fetch_unit_detail", return_value=changed_gap["gaps"][0]):
                    self.assertEqual(cli.cmd_ship_proof(make_args(lean_file, row_p=str(stale_row))), 1)

                # 7. Value unit without --k fails explicitly
                val_gap = {"gaps": [{"id": "L-meta-1", "kind": "value", "imports": ["PEqualNP.Defs"], "statement": "HasCircuitSize 6 1 @@VALUE@@"}]}
                _DESK_RAW["L-meta-1"] = val_gap
                with mock.patch.object(cli, "fetch_unit_detail", return_value=val_gap["gaps"][0]):
                    self.assertEqual(cli.cmd_ship_proof(make_args(v_file)), 1)

                # 8. ZAMA_LEAN_MEM_MB honored when --mem-mb=0
                seen_mem: list[int] = []
                def fake_remote_chk(_n, _r, _p, *, mem_mb=8000, timeout_s=300):
                    seen_mem.append(mem_mb)
                    return CommandResult(0, "", "", 0.1)

                dry_args = make_args(lean_file, dry_run=True, row_p=str(stale_row))
                dry_args.remote_lean = True
                old_env_mem = os.environ.get("ZAMA_LEAN_MEM_MB")
                os.environ["ZAMA_LEAN_MEM_MB"] = "6144"
                try:
                    with (
                        mock.patch.object(cli, "_pick_remote_lean_slot", return_value=(FleetNode("air", "u@h"), "~/pnp")),
                        mock.patch.object(cli, "check_remote_lean", side_effect=fake_remote_chk),
                    ):
                        self.assertEqual(cli.cmd_ship_proof(dry_args), 0)
                    self.assertEqual(seen_mem, [6144])

                    # 9. Lean/submit rc=2 must map to 1 (never collide with EXIT_SKIP=2)
                    def fake_rc2(_n, _r, _p, *, mem_mb=8000, timeout_s=300):
                        return CommandResult(2, "", "lean exited 2", 0.1)

                    with (
                        mock.patch.object(cli, "_pick_remote_lean_slot", return_value=(FleetNode("air", "u@h"), "~/pnp")),
                        mock.patch.object(cli, "check_remote_lean", side_effect=fake_rc2),
                    ):
                        self.assertEqual(cli.cmd_ship_proof(dry_args), 1)
                finally:
                    if old_env_mem is None:
                        os.environ.pop("ZAMA_LEAN_MEM_MB", None)
                    else:
                        os.environ["ZAMA_LEAN_MEM_MB"] = old_env_mem

    def test_check_exact_statement_live_row_and_v_guard_and_imports(self) -> None:
        cli = _load_zama_cli()
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            pnp_repo = base / "pnp"
            (pnp_repo / "tools").mkdir(parents=True)
            (pnp_repo / "tools" / "pnp.sh").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            (pnp_repo / "tools" / "pnp.sh").chmod(0o755)
            (pnp_repo / "lean" / "PEqualNP").mkdir(parents=True)
            cfg = load_config(ROOT)
            cfg = cfg.__class__(**{**cfg.__dict__, "pnp_repo": pnp_repo, "runs_dir": base / "runs", "ledger_path": base / "l.sqlite"})

            # f3b: Live row with `statement` + `module` (NO `template`, NO `kind`) bound 150 vs proof 180
            wrong_lean = base / "L_meta_20578.lean"
            wrong_lean.write_text(
                "import Mathlib\nimport PEqualNP.Defs\n"
                "theorem PEqualNP.Outside.L_meta_20578 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, "
                "PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 180) := by trivial\n",
                encoding="utf-8",
            )
            live_row = {
                "gaps": [{
                    "id": "L-meta-20578",
                    "module": "PEqualNP.Outside.L_meta_20578",
                    "imports": ["PEqualNP.Defs"],
                    "statement": "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 150",
                }]
            }
            live_row_p = base / "live_row.json"
            live_row_p.write_text(json.dumps(live_row), encoding="utf-8")

            ok_bad, _ = check_exact_statement(wrong_lean, live_row)
            self.assertFalse(ok_bad)

            # Statement containing internal `have x := ...` matches cleanly when exact
            have_lean = base / "L_meta_18894.lean"
            have_lean.write_text(
                "import PEqualNP.Defs\n"
                "theorem PEqualNP.Outside.L_meta_18894 : have x1 : Nat := 1; ∃ C : Nat, C ≤ x1 := by sorry\n",
                encoding="utf-8",
            )
            have_row = {
                "id": "L-meta-18894",
                "module": "PEqualNP.Outside.L_meta_18894",
                "imports": ["PEqualNP.Defs"],
                "statement": "have x1 : Nat := 1; ∃ C : Nat, C ≤ x1",
            }
            ok_have, msg_have = check_exact_statement(have_lean, have_row)
            self.assertTrue(ok_have, msg_have)

            # V_* on live-style non-value row lacking `kind` key must fail is_value_row + ship-proof
            self.assertFalse(is_value_row(live_row))
            v_live = base / "V_meta_20578.lean"
            v_live.write_text(wrong_lean.read_text(encoding="utf-8"), encoding="utf-8")

            # Strict imports: reject Std / Lean AND reject PEqualNP prefixes not in row['imports']
            live_imp_row = {
                "id": "L-meta-20578",
                "imports": ["PEqualNP.Defs", "PEqualNP.Library.Helpers.PromiseColTree"],
            }
            for bad_imp in ("PEqualNP", "PEqualNP.Library", "PEqualNP.Library.Helpers", "PEqualNP.Library.Other", "Std.Data.List", "Lean"):
                bad_imp_file = base / "bad_imp.lean"
                bad_imp_file.write_text(f"import {bad_imp}\n", encoding="utf-8")
                ok_bad_imp, msg_bad_imp = check_imports_ok(bad_imp_file, live_imp_row)
                self.assertFalse(ok_bad_imp, f"should reject {bad_imp}: {msg_bad_imp}")
            for good_imp in ("Mathlib", "Mathlib.Tactic", "PEqualNP.Defs", "PEqualNP.Library.Helpers.PromiseColTree"):
                good_imp_file = base / "good_imp.lean"
                good_imp_file.write_text(f"import {good_imp}\n", encoding="utf-8")
                ok_good_imp, msg_good_imp = check_imports_ok(good_imp_file, live_imp_row)
                self.assertTrue(ok_good_imp, f"should allow {good_imp}: {msg_good_imp}")

            with mock.patch.object(cli, "load_config", return_value=cfg):
                args_f3b = argparse.Namespace(
                    unit_id="L-meta-20578", lean_file=str(wrong_lean), k=None, remote_lean=True,
                    mem_mb=0, row=str(live_row_p), solver="manual", dry_run=True, unleased=False,
                )
                self.assertEqual(cli.cmd_ship_proof(args_f3b), 1)
                args_v = argparse.Namespace(
                    unit_id="L-meta-20578", lean_file=str(v_live), k=None, remote_lean=True,
                    mem_mb=0, row=str(live_row_p), solver="manual", dry_run=True, unleased=False,
                )
                self.assertEqual(cli.cmd_ship_proof(args_v), 1)

    def test_stale_overlay_unlinked_when_prebuilt_newer_and_symlink_resolved(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            real_repo = base / "real_repo"
            real_lean = real_repo / "lean"
            pb_root = real_lean / ".lake" / "build" / "lib" / "lean"
            (real_lean / "PEqualNP" / "Defs").mkdir(parents=True)
            (pb_root / "PEqualNP" / "Defs").mkdir(parents=True)
            sym_repo = base / "sym_repo"
            sym_repo.symlink_to(real_repo)
            sym_lean = sym_repo / "lean"

            src = real_lean / "PEqualNP" / "Defs" / "ModA.lean"
            src.write_text("-- modA\n", encoding="utf-8")
            pb_ol = pb_root / "PEqualNP" / "Defs" / "ModA.olean"

            overlay_root = _olean_overlay_dir(real_lean)
            shutil.rmtree(overlay_root, ignore_errors=True)
            ov_ol = overlay_root / "PEqualNP" / "Defs" / "ModA.olean"
            (ov_ol.parent).mkdir(parents=True, exist_ok=True)
            ov_ol.write_text("stale_overlay", encoding="utf-8")
            pb_ol.write_text("newer_prebuilt", encoding="utf-8")
            now = time.time()
            os.utime(src, (now - 100, now - 100))
            os.utime(ov_ol, (now - 50, now - 50))
            os.utime(pb_ol, (now, now))

            bridge = UpstreamBridge(sym_repo)
            called: list[list[str]] = []

            def fake_run(cmd, **_kwargs):
                called.append(cmd)
                return subprocess.CompletedProcess(cmd, 0, "", "")

            try:
                # 1. Newer prebuilt must unlink stale overlay instead of rebuilding or shadowing
                with mock.patch("zama_core.upstream.subprocess.run", side_effect=fake_run):
                    err = bridge._ensure_library_oleans(
                        sym_lean, "/usr/bin/lean", {"LEAN_PATH": str(pb_root)}, "import PEqualNP.Defs.ModA\n"
                    )
                self.assertIsNone(err)
                self.assertFalse(ov_ol.exists())
                self.assertEqual(called, [])

                # 2. When build IS needed via symlinked lean_dir, `-R` must use resolved real path
                pb_ol.unlink()
                def fake_compile(cmd, **_kwargs):
                    called.append(cmd)
                    out_p = Path(cmd[cmd.index("-o") + 1])
                    out_p.parent.mkdir(parents=True, exist_ok=True)
                    out_p.write_text("built", encoding="utf-8")
                    return subprocess.CompletedProcess(cmd, 0, "", "")

                with mock.patch("zama_core.upstream.subprocess.run", side_effect=fake_compile):
                    err2 = bridge._ensure_library_oleans(
                        sym_lean, "/usr/bin/lean", {"LEAN_PATH": str(pb_root)}, "import PEqualNP.Defs.ModA\n"
                    )
                self.assertIsNone(err2)
                self.assertEqual(len(called), 1)
                self.assertEqual(called[0][called[0].index("-R") + 1], str(real_lean.resolve()))
            finally:
                shutil.rmtree(overlay_root, ignore_errors=True)

    def test_resolve_mode_flags_heavy_zero_threshold_preserved(self) -> None:
        cli = _load_zama_cli()
        cfg = load_config(ROOT)
        cfg_h0 = cfg.__class__(**{**cfg.__dict__, "mode": "heavy", "min_points": 0})
        ns = argparse.Namespace(heavy=True, balanced=False, min_points=None)
        self.assertEqual(cli._resolve_mode_flags(ns, cfg_h0), (True, 0))


if __name__ == "__main__":
    unittest.main()
