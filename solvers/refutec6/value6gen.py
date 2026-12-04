#!/usr/bin/env python3
"""value6gen.py ROW.json OUTDIR -> V_meta_<N>__k<k>.lean for 6-input HasCircuitSize 6 value units.

Self-contained (works identically on Mac Mini M4 and Mac Air M5 via sol/build.sh):
  1. LB-first: native u64 LowU + Markov-1/2 (`ra/lowu_gen`, 0.01-0.08s) finds exact provable k_lb = L + markov.
  2. UB-direct: native multi-threaded CGP + 1-gate exact completion (`ra/cgp6_fast`) searches directly at K = k_lb.
  3. Emit self-contained Lean 4 proof from `templates/lowu_engine.lean` (<524KB).
  4. Optional fallback to ~/Zama/solvers/value6/solve.py for monotone (markov=0) or k<=10 edge cases.
Prints 'OK <path> k=<k>' per families.py contract.
"""
from __future__ import annotations
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RA = HERE / "ra"
LOWU_BIN = RA / "lowu_gen"
LOWU_SRC = RA / "lowu_gen.c"
CGPF_BIN = RA / "cgp6_fast"
CGPF_SRC = RA / "cgp6_fast.cpp"
V6F_BIN = RA / "v6front"
V6F_TMPL = HERE / "templates" / "v6front_head.lean"
ENGINE = HERE / "templates" / "lowu_engine.lean"
ZAMA_SOLVE = Path.home() / "Zama" / "solvers" / "value6" / "solve.py"

T0 = time.monotonic()


def log(m: str) -> None:
    print(f"[value6gen {time.monotonic() - T0:5.1f}s] {m}", file=sys.stderr, flush=True)


def parse_row(path: str):
    raw = json.load(open(path))
    if "gaps" in raw:
        m = re.search(r"(L-meta-\d+)", os.path.basename(path))
        row = next((g for g in raw["gaps"] if m and g.get("id") == m[1]), raw["gaps"][0])
    else:
        row = raw
    uid = row["id"]
    N = int(re.search(r"(\d+)$", uid)[1])
    blob = " ".join(str(row.get(k) or "") for k in ("title", "statement", "template"))
    tm = re.search(r"table\s+(\d+)", blob) or re.search(r"\((\d+)\s*:\s*ℕ\)\.testBit", blob)
    if not tm:
        raise ValueError(f"Could not extract 64-bit table T from {uid}")
    vmax = int(row.get("value_max") or 14)
    return uid, N, int(tm[1]), vmax, row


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


def eval6(gates: list[list[int]]) -> int:
    vals = [sum(((p >> i) & 1) << p for p in range(64)) for i in range(6)]
    full = (1 << 64) - 1
    for o, a, b in gates:
        if o == 0:
            vals.append(vals[a] & vals[b])
        elif o == 1:
            vals.append(vals[a] | vals[b])
        else:
            vals.append((~vals[a]) & full)
    return vals[-1]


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


def emit_lean(N: int, T: int, V: int, gates: list[list[int]], nlb: int, ch: tuple[int, ...], cert: dict) -> str:
    mod = f"V_meta_{N}__k{V}"
    engine = ENGINE.read_text(encoding="utf-8").replace("@@MOD@@", mod).replace("@@TAB@@", str(T))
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
    else:
        p0, p1 = ch
        lines.append(
            f"  thm_nm1 (p0 := {p0}) (p1 := {p1}) witG {out_wire} (by decide +kernel) (by decide)"
        )
        lines.append("    (by decide) (by decide) (by decide)")
        lines.append("    (by decide +kernel) (by decide +kernel)")
        lines.append("    (by decide +kernel) root_f")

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


def run_cgp_fast(T: int, k: int, secs: float, threads: int) -> list[list[int]] | None:
    try:
        p = subprocess.run(
            [str(CGPF_BIN), str(T), str(k), f"{secs:.2f}", str(threads), str(1 + (T & 0xffff))],
            capture_output=True,
            text=True,
            timeout=secs + 4.0,
        )
    except subprocess.TimeoutExpired:
        return None
    if p.returncode != 0 or not p.stdout.strip():
        return None
    raw = p.stdout.strip().split()
    rk = int(raw[0])
    gates = [[int(raw[1 + 3 * j]), int(raw[2 + 3 * j]), max(0, int(raw[3 + 3 * j]))] for j in range(rk)]
    if eval6(gates) != T:
        return None
    return gates


def solve_lb_first(N: int, T: int, vmax: int, out_dir: Path) -> tuple[bool, Path | None, int]:
    if not (LOWU_BIN.is_file() and CGPF_BIN.is_file() and ENGINE.is_file()):
        return False, None, 0
    nlb, ch = find_markov(T)
    if nlb == 0:
        return False, None, 0

    lowu_ms = int(os.environ.get("V6_LOWU_MS", "2500"))
    cgp_t = float(os.environ.get("V6_CGP_T", "6.0"))
    cgp_thr = int(os.environ.get("V6_CGP_THREADS", "4"))

    max_L = min(vmax - nlb, 12)
    min_L = max(1, min(vmax - nlb, 12) - 4)
    best_cert = None
    best_L = 0
    for L in range(max_L, min_L - 1, -1):
        try:
            p = subprocess.run(
                [str(LOWU_BIN), str(T), str(L), str(lowu_ms)],
                capture_output=True,
                text=True,
                timeout=lowu_ms / 1000.0 + 3.0,
            )
        except subprocess.TimeoutExpired:
            continue
        if p.returncode == 0 and p.stdout.strip():
            cert = json.loads(p.stdout)
            if cert.get("ok"):
                best_cert = cert
                best_L = L
                break

    if best_cert is None:
        log(f"lowu_gen failed for L={min_L}..{max_L}")
        return False, None, 0

    k_lb = best_L + nlb
    log(f"L-meta-{N} vmax={vmax} markov={nlb} LB k>={k_lb} (L={best_L})")
    gates = run_cgp_fast(T, k_lb, cgp_t, cgp_thr)
    if gates is None:
        log(f"cgp6_fast miss at k={k_lb} in {cgp_t:.1f}s")
        return False, None, 0

    k = len(gates)
    if k != k_lb:
        # Rare: circuit strictly smaller than k_lb? Should not happen, skip
        log(f"unexpected k={k} != k_lb={k_lb}")
        return False, None, 0

    lean_text = emit_lean(N, T, k, gates, nlb, ch, best_cert)
    nb = len(lean_text.encode("utf-8"))
    if nb >= 524288:
        log(f"FAIL: lean file {nb} bytes >= 524288")
        return False, None, 0

    out_path = out_dir / f"V_meta_{N}__k{k}.lean"
    out_path.write_text(lean_text, encoding="utf-8")
    log(f"OK k={k} bytes={nb}")
    return True, out_path, k


def gates_to_circuit_lean(gates: list[list[int]]) -> str:
    op_name = {0: "and", 1: "or", 2: "not"}
    parts = []
    for o, a, b in gates:
        if o == 2:
            parts.append(f"⟨.not, [{a}]⟩")
        else:
            parts.append(f"⟨.{op_name[o]}, [{a}, {b}]⟩")
    return f"⟨[{', '.join(parts)}], {6 + len(gates) - 1}⟩"


def solve_v6front(N: int, T: int, vmax: int, out_dir: Path, min_k: int = 12) -> tuple[bool, Path | None, int]:
    if not (V6F_BIN.is_file() and V6F_TMPL.is_file() and CGPF_BIN.is_file()):
        return False, None, 0
    max_lay = int(os.environ.get("V6_FRONT_MAX_LAYER", "512"))
    max_tot = int(os.environ.get("V6_FRONT_MAX_STATES", "600"))
    cgp_t = float(os.environ.get("V6_CGP_T", "8.0"))
    cgp_thr = int(os.environ.get("V6_CGP_THREADS", "2"))

    # Try highest provable k first (down from min(vmax, 14) to min_k)
    hi = min(vmax, 14)
    for k_cand in range(hi, max(12, min_k) - 1, -1):
        try:
            pr = subprocess.run(
                [str(V6F_BIN), "--probe", str(T), str(k_cand), str(max_lay), str(max_tot)],
                capture_output=True,
                text=True,
                timeout=12.0,
            )
        except subprocess.TimeoutExpired:
            continue
        if pr.returncode != 0:
            continue
        st_line = pr.stdout.strip().splitlines()[-1] if pr.stdout.strip() else ""
        log(f"L-meta-{N} v6front LB k>={k_cand} ({st_line})")
        gates = run_cgp_fast(T, k_cand, cgp_t, cgp_thr)
        if gates is None or len(gates) != k_cand:
            log(f"L-meta-{N} cgp6_fast miss at k={k_cand} in {cgp_t:.1f}s")
            continue
        ns = f"PEqualNP.Outside.V_meta_{N}__k{k_cand}"
        out_path = out_dir / f"V_meta_{N}__k{k_cand}.lean"
        wit = gates_to_circuit_lean(gates)
        try:
            em = subprocess.run(
                [
                    str(V6F_BIN),
                    "--emit",
                    str(T),
                    str(k_cand),
                    ns,
                    ns,
                    wit,
                    str(V6F_TMPL),
                    str(out_path),
                    str(max_lay),
                    str(max_tot),
                ],
                capture_output=True,
                text=True,
                timeout=15.0,
            )
        except subprocess.TimeoutExpired:
            continue
        if em.returncode != 0 or not out_path.is_file():
            log(f"L-meta-{N} v6front emit failed: {em.stderr.strip()}")
            continue
        nb = out_path.stat().st_size
        if nb >= 524288:
            log(f"L-meta-{N} v6front too large: {nb} bytes")
            out_path.unlink(missing_ok=True)
            continue
        log(f"OK v6front k={k_cand} bytes={nb} ({em.stdout.strip()})")
        return True, out_path, k_cand
    return False, None, 0


def main() -> int:
    if len(sys.argv) < 3:
        print("Usage: value6gen.py ROW.json OUTDIR", file=sys.stderr)
        return 2
    row_path, out_dir = sys.argv[1], Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)
    uid, N, T, vmax, row = parse_row(row_path)

    # 1. Self-contained fast LowU LB-first + multi-threaded CGP path (k<=12 fast lane)
    ok, lean_path, k = solve_lb_first(N, T, vmax, out_dir)
    if ok and lean_path is not None:
        print(f"OK {lean_path.resolve()} k={k}")
        return 0

    # 2. ExactFront chunked-BFS certifier (k=12..14, Petersen1887 binate/matrix clique + Markov)
    ok, lean_path, k = solve_v6front(N, T, vmax, out_dir)
    if ok and lean_path is not None:
        print(f"OK {lean_path.resolve()} k={k}")
        return 0

    # 2. Fallback to Zama solve.py ONLY for monotone (nlb=0) or small vmax<=10 on Mini
    if ZAMA_SOLVE.is_file() and (vmax <= 10 or find_markov(T)[0] == 0):
        r = subprocess.run([sys.executable, "-I", str(ZAMA_SOLVE), row_path, str(out_dir)], capture_output=True, text=True)
        if r.stderr:
            sys.stderr.write(r.stderr)
        m = re.search(r"^OK\s+(\S+)\s+k=(\d+)", r.stdout, re.M)
        if r.returncode == 0 and m and os.path.isfile(m[1]):
            print(f"OK {m[1]} k={m[2]}")
            return 0

    log(f"FAIL {uid}")
    return 3


if __name__ == "__main__":
    raise SystemExit(main())
