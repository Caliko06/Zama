#!/usr/bin/env python3
"""sixub solver: 'Six-input truth table <T> has an AND/OR/NOT circuit with at most <K> gates'.

Uses Zama's compiled `solvers/value6/cgp6_fast` to synthesize a fan-in-2 AND/OR/NOT circuit
of size <= K and emits a compact 15-line kernel-checked Lean 4 proof.
Prints `OK <lean_path>` on stdout.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CGP_BIN = HERE.parent / "value6" / "cgp6_fast"


def parse_row(row_path: Path) -> tuple[str, int, int]:
    row = json.loads(row_path.read_text(encoding="utf-8"))
    if isinstance(row.get("gaps"), list) and row["gaps"]:
        m_id = re.search(r"(L-[a-z]+-\d+)", row_path.name)
        uid_hint = m_id.group(1) if m_id else ""
        row = next((g for g in row["gaps"] if g.get("id") == uid_hint), row["gaps"][0])
    uid = str(row.get("id") or row.get("unit_id") or "")
    if not uid:
        m_id = re.search(r"(L-[a-z]+-\d+)", row_path.name)
        uid = m_id.group(1) if m_id else "L-meta-0"
    title = str(row.get("title") or "")
    m = re.search(r"truth table\s+(\d+)\s+has an AND/OR/NOT circuit with at most\s+(\d+)\s+gates", title, re.I)
    if not m:
        raise ValueError(f"title does not match sixub pattern: {title!r}")
    return uid, int(m.group(1)), int(m.group(2))


def run_cgp(table: int, max_k: int, secs: float = 12.0, threads: int = 4) -> tuple[list[tuple[int, int, int]], int] | None:
    if not CGP_BIN.is_file():
        raise FileNotFoundError(f"missing compiled binary: {CGP_BIN}")
    # Try multiple seeds within budget
    for seed in (1, 7, 42):
        per_try = max(1.5, secs / 3.0)
        res = subprocess.run(
            [str(CGP_BIN), str(table), str(max_k), f"{per_try:.1f}", str(threads), str(seed)],
            capture_output=True,
            text=True,
            timeout=int(per_try) + 15,
        )
        if res.returncode == 0 and res.stdout.strip():
            toks = [int(x) for x in res.stdout.strip().split()]
            n = toks[0]
            gates: list[tuple[int, int, int]] = []
            idx = 1
            for _ in range(n):
                op, a, b = toks[idx], toks[idx + 1], toks[idx + 2]
                gates.append((op, a, b))
                idx += 3
            if n <= max_k:
                return gates, 6 + n - 1
    return None


def emit_lean(uid: str, table: int, max_k: int, gates: list[tuple[int, int, int]], out_wire: int) -> str:
    mod = uid.replace("-", "_")
    gate_strs: list[str] = []
    for op, a, b in gates:
        if op == 0:
            gate_strs.append(f"⟨.and, [{a}, {b}]⟩")
        elif op == 1:
            gate_strs.append(f"⟨.or, [{a}, {b}]⟩")
        else:
            gate_strs.append(f"⟨.not, [{a}]⟩")
    gates_lit = ", ".join(gate_strs)
    return (
        "import PEqualNP.Defs\n\n"
        f"namespace PEqualNP.Outside.{mod}\n\n"
        "open PEqualNP.CircuitLowerBounds\n\n"
        f"def witness : Circuit := ⟨[{gates_lit}], {out_wire}⟩\n\n"
        f"end PEqualNP.Outside.{mod}\n\n"
        f"theorem PEqualNP.Outside.{mod} : PEqualNP.MetaComplexity.HasCircuitSize 6 "
        f"(fun x : Fin 6 → Bool => ({table} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) {max_k} :=\n"
        f"  ⟨PEqualNP.Outside.{mod}.witness,\n"
        f"   by simp [PEqualNP.Outside.{mod}.witness, PEqualNP.MetaComplexity.FanInTwo],\n"
        "   by decide,\n"
        "   by decide +kernel⟩\n"
    )


def main() -> int:
    if len(sys.argv) < 3:
        print("Usage: solve.py <row.json> <out_dir>", file=sys.stderr)
        return 2
    row_path = Path(sys.argv[1])
    out_dir = Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)
    uid, table, max_k = parse_row(row_path)
    secs = float(os.environ.get("SIXUB_TIME", "12.0"))
    found = run_cgp(table, max_k, secs=secs)
    if found is None:
        print(f"FAIL sixub {uid} T={table} K={max_k}", file=sys.stderr)
        return 1
    gates, out_wire = found
    mod = uid.replace("-", "_")
    out_path = out_dir / f"{mod}.lean"
    out_path.write_text(emit_lean(uid, table, max_k, gates, out_wire), encoding="utf-8")
    print(f"OK {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
