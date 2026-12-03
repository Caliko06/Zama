"""Tests for upgraded value6/foud6 cascades, stuckguard self-healing, and solver/overnight templates."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zama_core.config import load_config
from zama_core.registry import SolverRegistry
from zama_core.upstream import prelint_lean
from zama_core.watch import recover_stuck_state


class TestCascadeAndOvernight(unittest.TestCase):
    def test_multi_binary_build_targets_discovered(self) -> None:
        reg = SolverRegistry(ROOT / "solvers")
        by_name = {s.name: s for s in reg.solvers}
        v6_targets = {p.name for p in by_name["value6"].build_targets()}
        self.assertEqual(v6_targets, {"cgp6", "lowu_gen", "cgp6_fast", "v6front"})
        f6_targets = {p.name for p in by_name["foud6"].build_targets()}
        self.assertEqual(f6_targets, {"foud6", "foud6nb", "foud6split"})

    def test_stuckguard_clears_stale_git_lock_and_keeps_fresh(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            pnp_repo = base / "pequalnp"
            (pnp_repo / ".git").mkdir(parents=True)
            stale_lock = pnp_repo / ".git" / "index.lock"
            stale_lock.write_text("", encoding="utf-8")
            old_ts = time.time() - 120
            os.utime(stale_lock, (old_ts, old_ts))

            wt_dir = pnp_repo / ".git" / "worktrees" / "w1"
            wt_dir.mkdir(parents=True)
            fresh_lock = wt_dir / "index.lock"
            fresh_lock.write_text("", encoding="utf-8")

            cfg = load_config(ROOT)
            cfg = cfg.__class__(**{**cfg.__dict__, "pnp_repo": pnp_repo, "runs_dir": base / "runs"})

            with mock.patch("zama_core.watch._has_live_process_named", return_value=False):
                actions = recover_stuck_state(cfg, max_git_lock_s=60)

            self.assertFalse(stale_lock.exists())
            self.assertTrue(fresh_lock.exists())
            self.assertTrue(any("unlock_git:" in a for a in actions))

    def test_templates_and_docs_exist_and_prelint_clean(self) -> None:
        skel = ROOT / "templates" / "solver_skeleton"
        manifest = json.loads((skel / "solver.json").read_text(encoding="utf-8"))
        self.assertIn("command", manifest)
        self.assertIn("match_regex", manifest)
        tmpl = skel / "template.lean"
        res = prelint_lean(tmpl)
        self.assertTrue(res.ok, f"template.lean failed prelint: {res.errors}")
        for rel in (
            "docs/PLAYBOOK.md",
            "docs/RULES.md",
            "templates/overnight/local.zama-ship.plist",
            "templates/overnight/install-launchd.sh",
            "templates/overnight/uninstall-launchd.sh",
            "templates/overnight/zama-ship.service",
            "templates/overnight/night_watch.sh",
        ):
            self.assertTrue((ROOT / rel).is_file(), f"Missing {rel}")

    def test_value6_lb_first_cascade_solves_fixture(self) -> None:
        fixture = ROOT / "tests" / "fixtures" / "sample_value6.json"
        with tempfile.TemporaryDirectory() as td:
            proc = subprocess.run(
                [sys.executable, str(ROOT / "solvers" / "value6" / "solve.py"), str(fixture), td],
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(proc.returncode, 0, f"stderr={proc.stderr}")
            self.assertTrue(proc.stdout.strip().startswith("OK "), f"stdout={proc.stdout}")
            lean_path = Path(proc.stdout.strip().split()[1])
            self.assertTrue(lean_path.is_file())
            res = prelint_lean(lean_path)
            self.assertTrue(res.ok, f"prelint failed: {res.errors}")


if __name__ == "__main__":
    unittest.main()
