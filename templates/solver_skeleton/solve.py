#!/usr/bin/env python3
"""Zama solver plugin skeleton.

Contract:
    python3 solve.py <row.json> <out_dir>
Prints:
    OK <abs_path>            (for prove / refute units)
    OK <abs_path> k=<val>    (for value units)
Exit != 0 on failure.
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def slug_from_uid(uid: str) -> str:
    return re.sub(r"[^A-Za-z0-9_]+", "_", uid.removeprefix("L-")).strip("_")


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: solve.py <row.json> <out_dir>", file=sys.stderr)
        return 2
    row = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    if isinstance(row.get("gaps"), list) and row["gaps"]:
        row = row["gaps"][0]
    out_dir = Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)

    uid = str(row.get("id") or row.get("unit_id") or "L-unknown-0")
    kind = str(row.get("kind") or "prove")
    slug = slug_from_uid(uid)

    # TODO: replace with your actual witness / certificate search
    value_k: int | None = None
    if kind == "value":
        # Compute exact value_k here
        return 1

    mod = f"V_{slug}__k{value_k}" if kind == "value" else f"P_{slug}"
    imports = row.get("imports") or ["PEqualNP.Defs"]
    import_block = "\n".join(f"import {m}" for m in imports)
    statement = str(row.get("template") or row.get("statement") or "")
    if value_k is not None:
        statement = statement.replace("@@VALUE@@", str(value_k))

    tmpl = (HERE / "template.lean").read_text(encoding="utf-8")
    lean_src = (
        tmpl.replace("__IMPORTS__", import_block)
        .replace("__MOD__", mod)
        .replace("__STATEMENT__", statement)
    )
    out_path = (out_dir / f"{mod}.lean").resolve()
    out_path.write_text(lean_src, encoding="utf-8")
    if value_k is not None:
        print(f"OK {out_path} k={value_k}")
    else:
        print(f"OK {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
