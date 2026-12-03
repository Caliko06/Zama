#!/usr/bin/env python3
"""Starter template for a deterministic Zama solver plugin.

Copy `templates/solver_skeleton/` to `solvers/<your_solver>/` instead of starting from scratch.
Contract:
  python3 solve.py <row.json> <out_dir>
  - Writes one Lean 4 file (< 512 KiB) inside <out_dir>.
  - Prints `OK <abs_lean_path>` on stdout (optionally `k=<val>`) and exits 0.
  - Exits non-zero with a short diagnostic on stderr if the instance cannot be solved.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
TEMPLATE = HERE / "template.lean"
MAX_BYTES = 524_288


def parse_row(row_path: Path) -> tuple[str, dict]:
    raw = json.loads(row_path.read_text(encoding="utf-8"))
    if isinstance(raw.get("gaps"), list) and raw["gaps"]:
        m = re.search(r"(L-[a-z]+-\d+)", row_path.name)
        inner = next((g for g in raw["gaps"] if m and g.get("id") == m.group(1)), raw["gaps"][0])
    else:
        inner = raw
    uid = str(inner.get("id") or raw.get("id") or "L-meta-0")
    return uid, inner


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: solve.py <row.json> <out_dir>", file=sys.stderr)
        return 2
    row_path, out_dir = Path(sys.argv[1]), Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)

    uid, row = parse_row(row_path)
    slug = re.sub(r"^L-", "", uid).replace("-", "_")
    mod = f"V_{slug}"

    # 1. Extract parameters from row["statement"] / row["title"] / row["template"]
    # 2. Run your deterministic search (Python or compiled C/C++20 binary in HERE)
    # 3. Substitute certificate data into template.lean (never write boilerplate from scratch)
    lean_src = TEMPLATE.read_text(encoding="utf-8").replace("__MOD__", mod)

    if len(lean_src.encode("utf-8")) >= MAX_BYTES:
        print(f"SKIP: proof exceeds {MAX_BYTES} bytes", file=sys.stderr)
        return 1

    out_path = out_dir / f"{mod}.lean"
    out_path.write_text(lean_src, encoding="utf-8")
    print(f"OK {out_path.resolve()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
