"""Event-driven silent lookout (Vigia): watches board, daemons, and stealth state.

Runs with zero tokens while quiet. In `--watch` mode it stays silent and exits 0
with `EVENT <CODE> <detail>` only when human or agent attention is needed.
"""
from __future__ import annotations

import json
import os
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .config import Config
from .distill import find_unknown_families
from .race import fetch_board
from .registry import SolverRegistry


@dataclass(frozen=True)
class VigiaStatus:
    event: str
    detail: str
    stealth: bool
    board_total: int
    matched_open: int
    unknown_waves: int
    daemons_up: int
    daemons_down: list[str]
    ts: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "event": self.event,
            "detail": self.detail,
            "stealth": self.stealth,
            "board_total": self.board_total,
            "matched_open": self.matched_open,
            "unknown_waves": self.unknown_waves,
            "daemons_up": self.daemons_up,
            "daemons_down": self.daemons_down,
            "ts": self.ts,
        }


def is_stealth(cfg: Config) -> bool:
    return (cfg.runs_dir / "SLEEPING").exists()


def set_stealth(cfg: Config, enabled: bool) -> bool:
    flag = cfg.runs_dir / "SLEEPING"
    cfg.runs_dir.mkdir(parents=True, exist_ok=True)
    if enabled:
        flag.write_text(time.strftime("%Y-%m-%dT%H:%M:%SZ\n", time.gmtime()), encoding="utf-8")
    elif flag.exists():
        flag.unlink()
    return flag.exists()


def _pid_alive(pid: int | None) -> bool:
    if not pid or pid <= 0:
        return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def _inspect_daemons(pids_path: Path) -> tuple[int, list[str]]:
    if not pids_path.is_file():
        return 0, []
    try:
        data = json.loads(pids_path.read_text(encoding="utf-8"))
    except Exception:
        return 0, []
    up = 0
    down: list[str] = []
    for name, info in data.items():
        pid = info.get("pid") if isinstance(info, dict) else None
        if _pid_alive(pid):
            up += 1
        else:
            down.append(name)
    return up, down


def evaluate_once(
    cfg: Config,
    *,
    board_source: str | None = None,
    min_open: int = 2,
    was_stealth: bool | None = None,
) -> VigiaStatus:
    ts = time.strftime("%H:%M:%S", time.localtime())
    stealth = is_stealth(cfg)
    up, down = _inspect_daemons(cfg.runs_dir / "pids.json")

    try:
        board = fetch_board(board_source)
    except Exception as exc:
        return VigiaStatus("SIN_DATOS", f"board fetch failed: {exc}", stealth, 0, 0, 0, up, down, ts)

    reg = SolverRegistry(cfg.root / "solvers", auto_waves_path=cfg.runs_dir / "auto_waves.json")
    matched = sum(1 for row in board if reg.match(row))
    unknowns = find_unknown_families(reg, board, min_open=min_open)

    if was_stealth is True and not stealth:
        return VigiaStatus("DESPERTO", "stealth mode disabled", stealth, len(board), matched, len(unknowns), up, down, ts)
    if down and not stealth:
        return VigiaStatus("PIPE_CAIDO", f"daemons down: {', '.join(down)}", stealth, len(board), matched, len(unknowns), up, down, ts)
    if unknowns:
        top_sig, top_rows = unknowns[0]
        return VigiaStatus(
            "CHAMBA",
            f"{len(unknowns)} uncovered wave(s); top={len(top_rows)} open ({top_sig[:70]})",
            stealth,
            len(board),
            matched,
            len(unknowns),
            up,
            down,
            ts,
        )
    if len(board) > 0 and matched == 0:
        return VigiaStatus("SIN_GENERADOR", f"{len(board)} open units, 0 matched by current solvers", stealth, len(board), 0, 0, up, down, ts)
    if matched > 0 and up == 0 and not stealth:
        return VigiaStatus("OCIOSO", f"{matched} matched units available but no supervised daemon running", stealth, len(board), matched, 0, up, down, ts)

    return VigiaStatus("OK", f"board={len(board)} matched={matched} daemons_up={up} stealth={stealth}", stealth, len(board), matched, 0, up, down, ts)


def run_vigia(
    cfg: Config,
    *,
    board_source: str | None = None,
    min_open: int = 2,
    once: bool = False,
    poll_s: int = 15,
    as_json: bool = False,
) -> int:
    prev_stealth = is_stealth(cfg)
    while True:
        st = evaluate_once(cfg, board_source=board_source, min_open=min_open, was_stealth=prev_stealth)
        prev_stealth = st.stealth
        if once:
            if as_json:
                print(json.dumps(st.to_dict(), indent=2))
            else:
                print(f"EVENT {st.event} [{st.ts}] {st.detail}")
            return 0
        if st.event != "OK":
            if as_json:
                print(json.dumps(st.to_dict()))
            else:
                print(f"EVENT {st.event} [{st.ts}] {st.detail}")
            return 0
        time.sleep(poll_s)
