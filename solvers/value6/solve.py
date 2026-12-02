#!/usr/bin/env python3
"""value6 solver plugin: 6-input exact AND/OR/NOT fan-in-2 circuit size (HasCircuitSize 6).

Delegates synthesis/refutation to a configurable generator binary/script via
PNP_VALUE6_GEN (or <PNP_REPO>/.pnp/race/gen_value.py when available), emitting
a Lean 4 proof V_meta_<N>__k<k>.lean into out_dir.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path


def extract_unit_and_table(row: dict) -> tuple[str, int, int]:
    inner = row["gaps"][0] if isinstance(row.get("gaps"), list) and row["gaps"] else row
    uid = str(inner.get("id") or row.get("id") or "")
    m_n = re.search(r"L-meta-(\d+)", uid)
    num = m_n.group(1) if m_n else "0"
    blob = " ".join(str(inner.get(k) or "") for k in ("title", "statement", "template"))
    m_t = re.search(r"table\s+(\d+)", blob) or re.search(r"HasCircuitSize\s+6\s+(\d+)", blob)
    if not m_t:
        raise ValueError(f"Could not extract 6-input truth table from row {uid}")
    vmax = int(inner.get("value_max") or 10)
    return num, int(m_t.group(1)), vmax


def resolve_generator() -> Path | None:
    env_gen = os.environ.get("PNP_VALUE6_GEN", "").strip()
    if env_gen and Path(env_gen).is_file():
        return Path(env_gen)
    pnp_repo = os.environ.get("PNP_REPO", "").strip()
    if pnp_repo:
        cand = Path(pnp_repo) / ".pnp" / "race" / "gen_value.py"
        if cand.is_file():
            return cand
    return None


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: solve.py <row.json> <out_dir>", file=sys.stderr)
        return 2
    row = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    out_dir = Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)

    num, table, vmax = extract_unit_and_table(row)
    gen = resolve_generator()
    if gen is None:
        print("value6: set PNP_VALUE6_GEN (or PNP_REPO with .pnp/race/gen_value.py)", file=sys.stderr)
        return 1

    kfirst = min(int(os.environ.get("V6_KFIRST", "9")), vmax)
    tl = os.environ.get("V6_TL", "8")
    budget = os.environ.get("V6_BUDGET", "25")

    proc = subprocess.run(
        [sys.executable, str(gen), num, str(table), "--fast", "--kfirst", str(kfirst), "--tl", tl, "--budget", budget],
        capture_output=True,
        text=True,
        timeout=int(os.environ.get("V6_TIMEOUT", "110")),
    )
    if proc.returncode != 0:
        print((proc.stderr or proc.stdout).strip()[-240:], file=sys.stderr)
        return proc.returncode

    wip_dir = gen.parent.parent / "wip"
    matches = sorted(wip_dir.glob(f"V_meta_{num}__k*.lean"), key=lambda p: p.stat().st_mtime, reverse=True)
    if not matches:
        print(f"value6: generator succeeded but no V_meta_{num}__k*.lean found in {wip_dir}", file=sys.stderr)
        return 1

    dest = out_dir / matches[0].name
    shutil.copy2(matches[0], dest)
    print(str(dest))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
