"""Burst-release stealth-staged proofs: `python3 -m zama_core.flush [--submit] [--max N]`.

Each staged proof is re-gated against /desk/row first (taken units are dropped, never
submitted), then all survivors are submitted back-to-back so rivals see them at once.
"""
from __future__ import annotations

import argparse
import json
import shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from .config import load_config
from .ledger import Ledger
from .race import _DESK_RAW, desk_dead_reason, fetch_unit_detail
from .upstream import UpstreamBridge


def staged_dirs(runs_dir: Path) -> list[Path]:
    return sorted(p.parent for p in (runs_dir / "staged").glob("*/*/meta.json"))


def gate(unit_id: str) -> str:
    fetch_unit_detail(unit_id)
    return desk_dead_reason(unit_id, _DESK_RAW.pop(unit_id, None))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(prog="zama flush")
    ap.add_argument("--submit", action="store_true", help="really submit (default: dry run)")
    ap.add_argument("--max", type=int, default=0, help="release at most N proofs")
    args = ap.parse_args(argv)
    cfg = load_config()
    dirs = staged_dirs(cfg.runs_dir)
    metas = [json.loads((d / "meta.json").read_text()) for d in dirs]
    with ThreadPoolExecutor(16) as ex:
        verdicts = list(ex.map(lambda m: gate(m["unit_id"]), metas))
    live = [(d, m) for d, m, v in zip(dirs, metas, verdicts) if not v]
    dead = [(d, m, v) for d, m, v in zip(dirs, metas, verdicts) if v]
    if args.max:
        live = live[: args.max]
    print(f"[flush] staged={len(dirs)} dead={len(dead)} release={len(live)} submit={args.submit}")
    ledger = Ledger(cfg.ledger_path)
    for d, m, v in dead:
        ledger.upsert_unit(m["unit_id"], state="PR_EXISTS", solver=m["solver"], detail=f"flush {v}")
        shutil.rmtree(d, ignore_errors=True)
        print(f"  drop {m['unit_id']} {v}")
    if not args.submit:
        for _d, m in live:
            print(f"  ready {m['unit_id']} {m['solver']} {m['size_bytes']} B")
        return 0
    bridge = UpstreamBridge(cfg.pnp_repo, handle=cfg.pnp_handle, model=cfg.pnp_model)
    ok = 0
    for d, m in live:
        res = bridge.submit(m["unit_id"], d / m["lean_name"])
        good = res.rc == 0
        ok += good
        ledger.upsert_unit(m["unit_id"], state="SUBMITTED" if good else "STAGED", solver=m["solver"],
                           detail="flush burst" if good else (res.stderr or res.stdout)[:160])
        if good:
            shutil.rmtree(d, ignore_errors=True)
        print(f"  {'OK ' if good else 'ERR'} {m['unit_id']} rc={res.rc}")
    print(f"[flush] submitted {ok}/{len(live)}")
    return 0 if ok == len(live) else 1


if __name__ == "__main__":
    raise SystemExit(main())
