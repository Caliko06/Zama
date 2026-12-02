"""Tests for Shipping acceptance gates, verbatim runtime status, wave notifications, TUI & onboarding wizard."""
from __future__ import annotations

import os
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from zama_core.config import Config, load_config
from zama_core.onboard import _acceptance_smoke_check, run_onboard
from zama_core.status import (
    build_poll_reason,
    compute_verbatim_status,
    is_wave_notify_enabled,
    notify_new_wave,
    read_last_wave_alert,
    read_runtime_status,
    set_wave_notify_enabled,
    write_runtime_status,
)
from zama_core.tui import _render_ansi_frame, collect_snapshot, render_snapshot_text
from zama_core.upstream import UpstreamBridge, prelint_lean


def _make_cfg(td: Path) -> Config:
    (td / "solvers").mkdir(exist_ok=True)
    (td / "runs").mkdir(exist_ok=True)
    (td / ".env").write_text(
        f"PNP_REPO={td / 'pnp'}\nPNP_HANDLE=tester\nZAMA_LEDGER=ledger.sqlite\nZAMA_RUNS_DIR=runs\n",
        encoding="utf-8",
    )
    return load_config(td)


class TestShippingAcceptanceGates(unittest.TestCase):
    def test_prelint_blocks_axiom_and_template_mismatch(self) -> None:
        tpl = "theorem gap_42 : Nat.add 2 2 = @@VALUE@@ := by sorry"
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "ok.lean"
            p.write_text("theorem gap_42 : Nat.add 2 2 = 4 := by\n  rfl\n", encoding="utf-8")
            self.assertTrue(prelint_lean(p, template=tpl, value_k=4).ok)

            # Wrong value in theorem statement
            self.assertFalse(prelint_lean(p, template=tpl, value_k=5).ok)

            # Axiom forbidden
            p_ax = Path(td) / "ax.lean"
            p_ax.write_text("axiom magic : Nat.add 2 2 = 4\ntheorem gap_42 : Nat.add 2 2 = 4 := magic\n", encoding="utf-8")
            res = prelint_lean(p_ax, template=tpl, value_k=4)
            self.assertFalse(res.ok)
            self.assertTrue(any("axiom" in e for e in res.errors))

    def test_submit_ahead_calls_value_and_unleased_for_reserved(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bridge = UpstreamBridge(Path(td), handle="tester")
            calls: list[list[str]] = []

            def fake_run(args: list[str], timeout_s: int = 300):
                calls.append(list(args))
                return mock.Mock(rc=0, stdout="OK", stderr="", elapsed_s=0.1)

            bridge._run = fake_run  # type: ignore[method-assign]
            lean_p = Path(td) / "u.lean"
            lean_p.write_text("theorem x : True := by trivial\n", encoding="utf-8")

            res = bridge.submit_ahead("L-meta-1", lean_p, value_k=9, reserved=True)
            self.assertEqual(res.rc, 0)
            self.assertEqual(calls[0], ["value", "L-meta-1", "9"])
            self.assertEqual(calls[1][0], "submit")
            self.assertIn("--unleased", calls[1])


class TestVerbatimStatusAndAlerts(unittest.TestCase):
    def test_build_poll_reason_cases(self) -> None:
        st, r = build_poll_reason(
            board_open=0, board_error="HTTP 503", enqueued=0, inflight=0,
            matched_open=0, claimed_or_pr=0, already_solved=0, uncovered=0, submit_mode=False,
        )
        self.assertEqual(st, "DESK_ERROR")
        self.assertIn("unreachable", r.lower())

        st, r = build_poll_reason(
            board_open=25, board_error=None, enqueued=0, inflight=0,
            matched_open=25, claimed_or_pr=20, already_solved=5, uncovered=0, submit_mode=True,
        )
        self.assertEqual(st, "IDLE")
        self.assertIn("PRs open", r)

        st, r = build_poll_reason(
            board_open=12, board_error=None, enqueued=0, inflight=0,
            matched_open=0, claimed_or_pr=0, already_solved=0, uncovered=12, submit_mode=False,
        )
        self.assertEqual(st, "IDLE")
        self.assertIn("uncovered", r.lower())

    def test_compute_verbatim_and_wave_alerts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cfg = _make_cfg(Path(td))
            write_runtime_status(cfg, state="IDLE", reason="All PRs open/claimed: 10/10", board_open=10, board_claimed_or_pr=10)
            rt = read_runtime_status(cfg)

            self.assertEqual(compute_verbatim_status(supervisor_up=False, sleeping=False, runtime=rt)[0], "OFFLINE")
            self.assertEqual(compute_verbatim_status(supervisor_up=True, sleeping=True, runtime=rt)[0], "SLEEPING")
            st, reason = compute_verbatim_status(supervisor_up=True, sleeping=False, runtime=rt)
            self.assertEqual(st, "IDLE")
            self.assertIn("All PRs open", reason)

            self.assertTrue(is_wave_notify_enabled(cfg))
            set_wave_notify_enabled(cfg, False)
            self.assertFalse(is_wave_notify_enabled(cfg))

            os.environ["ZAMA_NO_OSASCRIPT"] = "1"
            try:
                first = notify_new_wave(cfg, whash="abc123", kind="ZERODAY", count=14, sample_title="New graph family")
                dup = notify_new_wave(cfg, whash="abc123", kind="ZERODAY", count=14, sample_title="New graph family")
            finally:
                os.environ.pop("ZAMA_NO_OSASCRIPT", None)
            self.assertIsNotNone(first)
            self.assertIsNone(dup)  # Deduped: never notifies twice for the same wave
            wa = read_last_wave_alert(cfg)
            self.assertEqual(wa["whash"], "abc123")
            self.assertEqual(wa["count"], 14)

            txt = render_snapshot_text(cfg)
            self.assertIn("STATUS:", txt)
            snap = collect_snapshot(cfg)
            frame = _render_ansi_frame(cfg, snap, width=160, height=32, frame=0, show_noise=True, flash_msg="")
            joined = "\n".join(frame)
            self.assertIn("s sleep/wake", joined)
            self.assertIn("k stop all", joined)
            self.assertIn("n wave alerts", joined)


class TestOnboardingWizard(unittest.TestCase):
    def test_acceptance_smoke_and_non_interactive_onboard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "solvers").mkdir()
            fake_pnp = root / "pequalnp"
            (fake_pnp / "tools").mkdir(parents=True)
            (fake_pnp / "tools" / "pnp.sh").write_text("#!/bin/sh\necho ok\n", encoding="utf-8")

            ok, msg = _acceptance_smoke_check(root)
            self.assertTrue(ok, msg)

            rc = run_onboard(
                root,
                non_interactive=True,
                pnp_repo_arg=str(fake_pnp),
                handle_arg="ExternalPlayer",
                fleet_arg="air=user@10.0.0.2:4",
                ai_arg="claude",
                skip_build=True,
            )
            self.assertEqual(rc, 0)
            env_text = (root / ".env").read_text(encoding="utf-8")
            self.assertIn(f"PNP_REPO={fake_pnp.resolve()}", env_text)
            self.assertIn("PNP_HANDLE=ExternalPlayer", env_text)
            self.assertIn("ZAMA_FLEET=air=user@10.0.0.2:4", env_text)
            self.assertIn("ZAMA_AI_PROVIDERS=claude", env_text)


if __name__ == "__main__":
    unittest.main()
