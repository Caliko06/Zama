"""Zama starts only from the TUI: no service, agent, cron job or flag can start the supervisor."""
import dataclasses
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from zama_core.config import load_config  # noqa: E402
from zama_core.watch import is_supervisor_running, save_start_opts  # noqa: E402


def zama(*args, env=None):
    e = {k: v for k, v in os.environ.items() if k != "ZAMA_ARMED"}
    e.update(env or {})
    return subprocess.run([sys.executable, str(ROOT / "zama"), *args], cwd=ROOT, env=e,
                          stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)


class ManualStartTest(unittest.TestCase):
    def test_watch_refuses_without_tui(self):
        r = zama("watch")
        self.assertEqual(r.returncode, 3, r.stderr)
        self.assertIn("starts only by hand", r.stderr)

    def test_on_refuses_without_terminal(self):
        r = zama("on")
        self.assertEqual(r.returncode, 3, r.stderr)

    def test_guard_only_still_runs(self):
        r = zama("watch", "--guard-only", "--dry-run")
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_removed_auto_start_flags(self):
        self.assertNotEqual(zama("ship", "--detach").returncode, 0)
        self.assertNotEqual(zama("ui", "--auto").returncode, 0)

    def test_start_opts_roundtrip(self):
        with tempfile.TemporaryDirectory() as td:
            cfg = dataclasses.replace(load_config(ROOT), runs_dir=Path(td))
            save_start_opts(cfg, workers=2, submit=False)
            self.assertTrue((Path(td) / "start_opts.json").is_file())
            self.assertFalse(is_supervisor_running(cfg))


if __name__ == "__main__":
    unittest.main()
