"""Explicit runtime status (verbatim reason) & new-wave notification control plane."""
from __future__ import annotations

import json
import os
import platform
import subprocess
import time
from pathlib import Path
from typing import Any

from .config import Config

RUNTIME_STATUS_FILE = "runtime_status.json"
PREFS_FILE = "prefs.json"
WAVE_ALERT_FILE = "last_wave_alert.json"
NOTIFIED_WAVES_FILE = "notified_waves.json"
DEFAULT_NOTIFY_COOLDOWN_S = 60.0


def _atomic_write_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def _read_json(path: Path) -> dict[str, Any]:
    if not path.is_file():
        return {}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


def write_runtime_status(
    cfg: Config,
    *,
    state: str,
    reason: str,
    board_open: int = 0,
    board_matched: int = 0,
    board_claimed_or_pr: int = 0,
    board_already_solved: int = 0,
    board_uncovered: int = 0,
    inflight: int = 0,
    submit_mode: bool = False,
) -> dict[str, Any]:
    """Atomically persist the live verbatim working/idle reason for TUI & CLI."""
    payload = {
        "state": state,
        "reason": reason,
        "board_open": board_open,
        "board_matched": board_matched,
        "board_claimed_or_pr": board_claimed_or_pr,
        "board_already_solved": board_already_solved,
        "board_uncovered": board_uncovered,
        "inflight": inflight,
        "submit_mode": submit_mode,
        "updated_at": time.time(),
    }
    _atomic_write_json(cfg.runs_dir / RUNTIME_STATUS_FILE, payload)
    return payload


def read_runtime_status(cfg: Config) -> dict[str, Any]:
    return _read_json(cfg.runs_dir / RUNTIME_STATUS_FILE)


def compute_verbatim_status(
    *,
    supervisor_up: bool,
    sleeping: bool,
    runtime: dict[str, Any],
    active_solving: int = 0,
    active_lean: int = 0,
    active_submit: int = 0,
    now_ts: float | None = None,
) -> tuple[str, str]:
    """Return (STATE_CODE, verbatim_human_reason) derived from live evidence."""
    now = now_ts if now_ts is not None else time.time()
    if not supervisor_up:
        return ("OFFLINE", "OFF: nothing runs. Press a here to start; it starts no other way")
    if sleeping:
        return ("SLEEPING", "Paused by user in sleep mode (press s to wake)")

    total_active = active_solving + active_lean + active_submit
    if total_active > 0:
        parts: list[str] = []
        if active_solving:
            parts.append(f"{active_solving} solving")
        if active_lean:
            parts.append(f"{active_lean} lean")
        if active_submit:
            parts.append(f"{active_submit} submitting")
        mode = "live PRs" if runtime.get("submit_mode") else "verify-only"
        return ("WORKING", f"Active ({mode}): " + ", ".join(parts))

    if not runtime:
        return ("STARTING", "Supervisor awake, waiting for first board poll...")

    updated_at = float(runtime.get("updated_at") or 0.0)
    age = now - updated_at if updated_at > 0 else 0.0
    if updated_at > 0 and age > 90.0:
        return ("STALLED", f"Race heartbeat stale ({int(age)}s since last poll)")

    state = str(runtime.get("state") or "IDLE").upper()
    reason = str(runtime.get("reason") or "").strip()
    if reason:
        return (state, reason)
    return ("IDLE", "Standing by for new open units")


def build_poll_reason(
    *,
    board_open: int,
    board_error: str | None,
    enqueued: int,
    inflight: int,
    matched_open: int,
    claimed_or_pr: int,
    already_solved: int,
    uncovered: int,
    submit_mode: bool,
) -> tuple[str, str]:
    """Produce an exact, evidence-based (state, verbatim_reason) after each board poll."""
    mode = "live PRs" if submit_mode else "verify-only"
    if board_error:
        return ("DESK_ERROR", f"Desk unreachable or closed ({board_error})")
    if enqueued > 0 or inflight > 0:
        return ("WORKING", f"Active ({mode}): {inflight} in-flight, {enqueued} newly queued")
    if board_open == 0:
        return ("IDLE", "Desk empty or closed: 0 open units on board")
    if matched_open == 0 and uncovered > 0:
        return (
            "IDLE",
            f"No matching solvers: {uncovered} open units from new/uncovered families (autoprobe watching)",
        )
    if claimed_or_pr > 0 and already_solved > 0:
        return (
            "IDLE",
            f"No new work: {board_open} open ({claimed_or_pr} PRs open/claimed, {already_solved} already solved)",
        )
    if claimed_or_pr > 0:
        return (
            "IDLE",
            f"All PRs open/claimed: {claimed_or_pr}/{board_open} open units already have PRs",
        )
    if already_solved > 0:
        return (
            "IDLE",
            f"All matched units solved: {already_solved}/{board_open} already verified in ledger",
        )
    return ("IDLE", f"No eligible units ({board_open} open on board)")


def is_wave_notify_enabled(cfg: Config) -> bool:
    prefs = _read_json(cfg.runs_dir / PREFS_FILE)
    if "wave_notify" in prefs:
        return bool(prefs["wave_notify"])
    return True  # Default ON so new waves are never missed


def set_wave_notify_enabled(cfg: Config, enabled: bool) -> bool:
    prefs = _read_json(cfg.runs_dir / PREFS_FILE)
    prefs["wave_notify"] = bool(enabled)
    _atomic_write_json(cfg.runs_dir / PREFS_FILE, prefs)
    return bool(enabled)


def read_last_wave_alert(cfg: Config) -> dict[str, Any]:
    return _read_json(cfg.runs_dir / WAVE_ALERT_FILE)


def notify_new_wave(
    cfg: Config,
    *,
    whash: str,
    kind: str,
    count: int,
    sample_title: str,
    solver: str = "",
    cooldown_s: float = DEFAULT_NOTIFY_COOLDOWN_S,
) -> dict[str, Any] | None:
    """Persist new-wave alert and fire at most one deduped, rate-limited desktop notification."""
    state_path = cfg.runs_dir / NOTIFIED_WAVES_FILE
    state = _read_json(state_path)
    seen_hashes: list[str] = list(state.get("whashes") or [])
    if whash in seen_hashes:
        return None  # Already notified for this wave — never re-spam

    now = time.time()
    last_os_ts = float(state.get("last_os_notify_ts") or 0.0)

    payload = {
        "whash": whash,
        "kind": kind,
        "count": count,
        "sample_title": " ".join(sample_title.split())[:140],
        "solver": solver,
        "ts": now,
    }
    _atomic_write_json(cfg.runs_dir / WAVE_ALERT_FILE, payload)

    seen_hashes.append(whash)
    # Keep bounded history of last 500 wave hashes
    state["whashes"] = seen_hashes[-500:]

    should_fire_os = (
        is_wave_notify_enabled(cfg)
        and (now - last_os_ts) >= max(0.0, cooldown_s)
        and platform.system() == "Darwin"
        and not os.environ.get("ZAMA_NO_OSASCRIPT")
    )
    if should_fire_os:
        state["last_os_notify_ts"] = now
        title = f"Zama: New Wave ({kind})"
        body = f"{count} units: {payload['sample_title'][:90]}"
        safe_title = title.replace('"', '\\"')
        safe_body = body.replace('"', '\\"')
        try:
            subprocess.Popen(
                ["osascript", "-e", f'display notification "{safe_body}" with title "{safe_title}"'],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
        except Exception:
            pass

    _atomic_write_json(state_path, state)
    return payload
