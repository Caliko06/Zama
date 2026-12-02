#!/usr/bin/env python3
"""lowu_k11.py — Native u64 LowU + Markov-1/2 exact value6 solver (k=8..12) using lowu_engine.lean.

Usage: lowu_k11.py <N> <T_u64> <k> --gates <json_or_path> --out <outdir> [--tl <sec>]
Emits <outdir>/V_meta_<N>__k<k>.lean (<524KB) and prints its path on stdout.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIN = HERE / "lowu_gen"
SRC = HERE / "lowu_gen.c"
ENGINE = HERE / "ref" / "lowu_engine.lean"


def ensure_bin() -> Path:
    if not BIN.is_file() or BIN.stat().st_mtime < SRC.stat().st_mtime:
        tmp = HERE / f".lowu_gen.{os.getpid()}.tmp"
        subprocess.check_call(["cc", "-O3", str(SRC), "-o", str(tmp)])
        os.replace(tmp, BIN)
    return BIN


def find_markov(T: int) -> tuple[int, tuple[int, ...]]:
    ones = [p for p in range(64) if (T >> p) & 1]
    zeros = [p for p in range(64) if not ((T >> p) & 1)]
    for p0 in ones:
        for p1 in zeros:
            if (p0 & p1) != p0:
                continue
            for p2 in ones:
                if (p1 & p2) != p1:
                    continue
                for p3 in zeros:
                    if (p2 & p3) == p2:
                        return 2, (p0, p1, p2, p3)
    for p0 in ones:
        for p1 in zeros:
            if (p0 & p1) == p0:
                return 1, (p0, p1)
    return 0, ()


def rf_sub_proof(rf_idx: list[int], prefix: str = "rf_f_") -> str:
    if not rf_idx:
        return "trivial"
    s = "trivial"
    for idx in reversed(rf_idx):
        s = f"⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, {prefix}{idx}⟩, {s}⟩"
    return s


def fmt_node(name: str, nd: dict, prefix: str = "rf_f_") -> list[str]:
    Z = nd["Z"]
    L = nd["L"]
    k = nd["k"]
    flip = "true" if nd["flip"] else "false"
    mask = nd["mask"]
    pts = nd["pts"]
    rf_idx = nd["rf_idx"]
    # Gather rfZ and rfL from caller-annotated fields
    rfZ = nd["rfZ"]
    rfL = nd["rfL"]
    out = [
        f"def {name}_pts : List Nat := [{', '.join(map(str, pts))}]",
        f"def {name}_Z : List Nat := [{', '.join(map(str, rfZ))}]",
        f"def {name}_L : List Nat := [{', '.join(map(str, rfL))}]",
    ]
    sub_p = rf_sub_proof(rf_idx, prefix)
    if nd.get("use_trace"):
        mpts = [1 << p for p in pts]
        tr = nd.get("tr", [])
        out.append(f"def {name}_mpts : List Nat := [{', '.join(map(str, mpts))}]")
        out.append(f"def {name}_tr : List Nat := [{', '.join(map(str, tr))}]")
        out.append("set_option maxHeartbeats 0 in")
        out.append("set_option maxRecDepth 262144 in")
        out.append(f"theorem {name} : LowU true {Z} tabT {L} :=")
        out.append(
            f"  prove_lowU_T true {flip} {Z} tabT {mask} {name}_pts {name}_mpts {name}_Z {name}_L {k} {name}_tr"
        )
        out.append("    (by decide +kernel)")
        out.append("    (by decide +kernel)")
        out.append(f"    {sub_p}")
        out.append("    (by decide +kernel)")
    else:
        out.append("set_option maxHeartbeats 0 in")
        out.append("set_option maxRecDepth 262144 in")
        out.append(f"theorem {name} : LowU true {Z} tabT {L} :=")
        out.append(
            f"  prove_lowU true {flip} {Z} tabT {mask} {name}_pts {name}_Z {name}_L {k}"
        )
        out.append("    (by decide +kernel)")
        out.append(f"    {sub_p}")
        out.append("    (by decide +kernel)")
    return out


def emit_lean(N: str, T: int, V: int, gates: list[list[int]], nlb: int, ch: tuple[int, ...], cert: dict) -> str:
    mod = f"V_meta_{N}__k{V}"
    engine = ENGINE.read_text().replace("@@MOD@@", mod).replace("@@TAB@@", str(T))
    # witG format: [(op, a, b), ...] where op=0 and, 1 or, 2 not (with b=0 for not)
    wit_pairs = ", ".join(f"({op}, {a}, {0 if op == 2 else b})" for op, a, b in gates)
    out_wire = 6 + len(gates) - 1

    nodes = cert["nodes"]
    for nd in nodes:
        nd["rfZ"] = [nodes[i]["Z"] for i in nd["rf_idx"]]
        nd["rfL"] = [nodes[i]["L"] for i in nd["rf_idx"]]
    root = cert["root"]
    root["rfZ"] = [nodes[i]["Z"] for i in root["rf_idx"]]
    root["rfL"] = [nodes[i]["L"] for i in root["rf_idx"]]

    lines = [engine.rstrip(), f"def witG : List (Nat × Nat × Nat) := [{wit_pairs}]"]
    for i, nd in enumerate(nodes):
        lines.extend(fmt_node(f"rf_f_{i}", nd))
    lines.extend(fmt_node("root_f", root))

    lines.append("set_option maxHeartbeats 0 in")
    lines.append(f"theorem main_thm : HasCircuitSize 6 (fOf tabT) {V} ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → {V} ≤ t :=")
    if nlb == 2:
        p0, p1, p2, p3 = ch
        lines.append(
            f"  thm_nm2 (p0 := {p0}) (p1 := {p1}) (p2 := {p2}) (p3 := {p3}) witG {out_wire} (by decide +kernel) (by decide)"
        )
        lines.append("    (by decide) (by decide) (by decide) (by decide)")
        lines.append("    (by decide) (by decide) (by decide)")
        lines.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        lines.append("    (by decide +kernel) root_f")
    elif nlb == 1:
        p0, p1 = ch
        lines.append(
            f"  thm_nm1 (p0 := {p0}) (p1 := {p1}) witG {out_wire} (by decide +kernel) (by decide)"
        )
        lines.append("    (by decide) (by decide) (by decide)")
        lines.append("    (by decide +kernel) (by decide +kernel)")
        lines.append("    (by decide +kernel) root_f")
    else:
        raise ValueError("Monotone function requires thm_mono (handled by gen10_dev)")

    lines.append("")
    lines.append(f"end PEqualNP.Outside.{mod}")
    lines.append("")
    lines.append(
        f"theorem PEqualNP.Outside.{mod} : "
        f"PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) {V} ∧ "
        f"∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → {V} ≤ t :="
    )
    lines.append(f"  PEqualNP.Outside.{mod}.main_thm")
    return "\n".join(lines) + "\n"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("N")
    ap.add_argument("T", type=int)
    ap.add_argument("k", type=int)
    ap.add_argument("--gates", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--tl", type=float, default=8.0)
    args = ap.parse_args()

    gates = json.loads(Path(args.gates).read_text()) if os.path.exists(args.gates) else json.loads(args.gates)
    if isinstance(gates, dict):
        gates = gates["circuit"]
    if len(gates) != args.k:
        print(f"FAIL: gate count {len(gates)} != k={args.k}", file=sys.stderr)
        return 1

    nlb, ch = find_markov(args.T)
    if nlb == 0:
        print("FAIL: monotone function (nlb=0)", file=sys.stderr)
        return 1

    target_L = args.k - nlb
    bin_path = ensure_bin()
    t0 = time.monotonic()
    p = subprocess.run(
        [str(bin_path), str(args.T), str(target_L), str(int(args.tl * 1000))],
        capture_output=True,
        text=True,
        timeout=args.tl + 5.0,
    )
    if p.returncode != 0 or not p.stdout.strip():
        print(f"FAIL: lowu_gen rc={p.returncode} {p.stdout.strip()[:160]} {p.stderr.strip()[:160]}", file=sys.stderr)
        return 1

    cert = json.loads(p.stdout)
    if not cert.get("ok"):
        print(f"FAIL: lowu_gen not ok: {p.stdout.strip()[:160]}", file=sys.stderr)
        return 1

    lean_text = emit_lean(args.N, args.T, args.k, gates, nlb, ch, cert)
    nb = len(lean_text.encode("utf-8"))
    if nb >= 524288:
        print(f"FAIL: file would be {nb} bytes >= 524288", file=sys.stderr)
        return 1

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / f"V_meta_{args.N}__k{args.k}.lean"
    out_path.write_text(lean_text, encoding="utf-8")
    print(
        f"[lowu_k11 {time.monotonic() - t0:4.2f}s] wrote {out_path.name} k={args.k} markov={nlb} L={target_L} bytes={nb}",
        file=sys.stderr,
    )
    print(str(out_path))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
