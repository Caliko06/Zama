#!/usr/bin/env python3
"""foud6ub.py <row.json> <out_dir>: upper-bound child generator for 6x6 one-active-row-and-column waves:
  - FanInTwo + ReadsBack 12 + notCount C <= N + C.size <= K + Represents (6x6 T) C
  - FanInTwo + ReadsBack 12 + C.size <= K + Represents (6x6 T) C  (unrestricted NOTs)
  - Monotone2 + ReadsBack 12 + C.size <= K + Represents (6x6 T) C (monotone AND/OR)

Strategy:
  1. Instant lookup in solvers/foud6ub/cert6/ (or $CERT6_DIR)/{one,anynot}_<T>.json.
  2. Fast CGP search: ra/cgp6_1not (one-NOT) or ra/cgp6_anynot (unrestricted), or ub6sat.m1_solve (monotone).
  3. Independent 36-point evaluation before emitting Lean.
Prints `OK <path> k=0`; exits 2 on non-matching statement, 3 on no witness found (never fakes).
"""
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
RA = os.path.join(HERE, "ra")
CERT6 = os.environ.get("CERT6_DIR", os.path.join(HERE, "cert6"))
FULL = (1 << 36) - 1
INP = [0x3F << (6 * i) for i in range(6)] + [0x41041041 << j for j in range(6)]
OP_NAME = {0: "and", 1: "or", 2: "not", "and": "and", "or": "or", "not": "not"}

TB = re.compile(
    r"C\.size ≤ (\d+) ∧\s*PEqualNP\.Represents\.Represents \(fun \((?:i j|i : Fin 6\) \(j) : Fin 6\) => "
    r"Nat\.testBit (\d+) \(6 \* i\.val \+ j\.val\)\) C\)?\s*$"
)


def verify_witness(T: int, K: int, gates: list[tuple[str, int, int | None]], out_wire: int,
                   mono: bool, max_not: int | None) -> bool:
    if len(gates) > K or out_wire < 0 or out_wire >= 12 + len(gates):
        return False
    vals = list(INP)
    nots = 0
    for i, (op, a, b) in enumerate(gates):
        w = 12 + i
        if a < 0 or a >= w:
            return False
        if op == "not":
            if mono:
                return False
            nots += 1
            vals.append((~vals[a]) & FULL)
        elif op == "and":
            if b is None or b < 0 or b >= w:
                return False
            vals.append(vals[a] & vals[b])
        elif op == "or":
            if b is None or b < 0 or b >= w:
                return False
            vals.append(vals[a] | vals[b])
        else:
            return False
    if max_not is not None and nots > max_not:
        return False
    return vals[out_wire] == T


def norm_gates(raw_gates) -> list[tuple[str, int, int | None]]:
    out = []
    for g in raw_gates:
        op = OP_NAME[g[0]]
        a = int(g[1])
        b = None if op == "not" else int(g[2])
        out.append((op, a, b))
    return out


def lookup_cert6(T: int, K: int, mono: bool, max_not: int | None):
    """Returns (gates, out_wire, src) on witness hit, ('IMPOSSIBLE', lb_k, src) if cert6 proves no <=K circuit exists, or None."""
    if not os.path.isdir(CERT6):
        return None
    impossible = None
    for pref in ("one", "anynot"):
        fp = os.path.join(CERT6, f"{pref}_{T}.json")
        if not os.path.exists(fp):
            continue
        try:
            d = json.load(open(fp))
        except Exception:
            continue
        cands = []
        if isinstance(d.get("ub"), dict) and d["ub"].get("gates"):
            u = d["ub"]
            cands.append((u["gates"], int(u.get("out", 11 + len(u["gates"])))))
        if d.get("gates"):
            cands.append((d["gates"], int(d.get("out_wire", 11 + len(d["gates"])))))
        for raw, out_w in cands:
            try:
                gs = norm_gates(raw)
            except Exception:
                continue
            if verify_witness(T, K, gs, out_w, mono, max_not):
                return gs, out_w, f"cert6:{pref}"
        # Short-circuit: anynot/one LB proves no unrestricted-NOT circuit <= lb_k exists (stronger than one-NOT & mono)
        lb_k = d["lb"].get("K") if isinstance(d.get("lb"), dict) else d.get("K")
        if isinstance(lb_k, int) and lb_k >= K:
            impossible = ("IMPOSSIBLE", lb_k, f"cert6:{pref}")
    return impossible


def run_cgp_1not(T: int, K: int, tlim: float):
    exe = os.path.join(RA, "cgp6_1not")
    if not os.path.exists(exe):
        return None
    p = subprocess.run([exe, str(T), str(K), f"{tlim:.1f}"],
                       capture_output=True, text=True, timeout=int(tlim) + 15)
    if p.returncode != 0:
        return None
    gates, out_w = [], None
    for ln in p.stdout.splitlines():
        parts = ln.strip().split()
        if not parts or parts[0] == "OK":
            continue
        if parts[0] == "OUT":
            out_w = int(parts[1])
        elif parts[0] in ("and", "or", "not"):
            op = parts[0]
            a = int(parts[1])
            b = None if op == "not" else int(parts[2])
            gates.append((op, a, b))
    if out_w is None:
        out_w = 11 + len(gates)
    return gates, out_w, "cgp6_1not"


def run_cgp_mono(T: int, K: int, tlim: float):
    exe = os.path.join(RA, "cgp6_mono")
    if not os.path.exists(exe):
        return None
    threads = os.environ.get("FOUD6UB_THREADS", "8")
    p = subprocess.run([exe, str(T), str(K), f"{max(0.5, tlim):.1f}", threads],
                       capture_output=True, text=True, timeout=int(tlim) + 15)
    if p.returncode != 0 or not p.stdout.strip():
        return None
    toks = p.stdout.strip().split()
    n = int(toks[0])
    if len(toks) < 1 + 3 * n:
        return None
    raw = [[int(toks[1 + 3 * i]), int(toks[2 + 3 * i]), int(toks[3 + 3 * i])] for i in range(n)]
    return norm_gates(raw), 11 + n, "cgp6_mono"


def run_cgp_anynot(T: int, K: int, tlim: float):
    exe = os.path.join(RA, "cgp6_anynot")
    if not os.path.exists(exe):
        return None
    threads = os.environ.get("FOUD6UB_THREADS", "2")
    p = subprocess.run([exe, str(T), str(K), str(max(1, int(tlim))), threads],
                       capture_output=True, text=True, timeout=int(tlim) + 15)
    if p.returncode != 0 or not p.stdout.strip():
        return None
    toks = p.stdout.strip().split()
    n = int(toks[0])
    if len(toks) < 1 + 3 * n:
        return None
    raw = [[int(toks[1 + 3 * i]), int(toks[2 + 3 * i]), int(toks[3 + 3 * i])] for i in range(n)]
    return norm_gates(raw), 11 + n, "cgp6_anynot"


def main() -> int:
    row = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    if "gaps" in row:
        row = row["gaps"][0] if len(row["gaps"]) == 1 else next(
            g for g in row["gaps"] if g["id"] in os.path.basename(sys.argv[1])
        )
    st = row["statement"].strip()
    flat = " ".join(st.split())
    m = TB.search(flat)
    if (not m or not flat.startswith("(∃ C : PEqualNP.CircuitLowerBounds.Circuit,")
            or "PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧" not in flat):
        print("SKIP: not a six-by-six upper-bound statement", file=sys.stderr)
        return 2

    K, T = int(m[1]), int(m[2])
    mono = "PEqualNP.MetaComplexity.Monotone2 C ∧" in flat
    mn = re.search(r"PEqualNP\.NotBracket\.notCount C ≤ (\d+) ∧", flat)
    if mono:
        if mn:
            print("SKIP: monotone with notCount", file=sys.stderr)
            return 2
        max_not = 0
    else:
        if "PEqualNP.MetaComplexity.FanInTwo C ∧" not in flat:
            print("SKIP: unknown gate class", file=sys.stderr)
            return 2
        max_not = int(mn[1]) if mn else None

    t0 = time.time()
    tlim = float(os.environ.get("FOUD6UB_T", "25"))
    res = lookup_cert6(T, K, mono, max_not)
    if res is not None and res[0] == "IMPOSSIBLE":
        print(f"FAIL impossible K={K} <= proved LB {res[1]} ({res[2]}) in {time.time() - t0:.2f}s", file=sys.stderr)
        return 3
    if res is None:
        sys.path.insert(0, HERE)
        import ub6sat
        if mono:
            res = run_cgp_mono(T, K, min(tlim, 12.0))  # 8-thread bit-parallel monotone CGP first, SAT fallback
            if res is None:
                gs = ub6sat.m1_solve(T, K, max(2.0, tlim - (time.time() - t0)), None, None)
                if gs is not None:
                    res = (gs, 11 + len(gs), "ub6sat:m1")
                else:
                    rem = max(3.0, tlim - (time.time() - t0))
                    gs = ub6sat.solve(T, K, 0, rem, jobs=4)
                    if gs is not None:
                        res = (gs, 11 + len(gs), "ub6sat:0")
        elif max_not == 1:
            res = run_cgp_1not(T, K, min(tlim, 12.0))
            if res is None:
                rem = max(3.0, tlim - (time.time() - t0))
                gs = ub6sat.solve(T, K, 1, rem, jobs=4)
                if gs is not None:
                    res = (gs, 11 + len(gs), "ub6sat:1")
        else:
            res = run_cgp_anynot(T, K, min(tlim, 12.0))
            if res is None and max_not is None:
                rem = max(3.0, tlim - (time.time() - t0))
                if rem >= 3.0:
                    gs = ub6sat.solve(T, K, -1, rem, jobs=4)
                    if gs is not None:
                        res = (gs, 11 + len(gs), "ub6sat:any")

    if res is None:
        print(f"FAIL no witness <= {K} (mono={mono}, max_not={max_not}) in {time.time() - t0:.1f}s", file=sys.stderr)
        return 3

    gates, out_wire, src = res
    if not verify_witness(T, K, gates, out_wire, mono, max_not):
        print(f"FAIL witness from {src} failed 36-point check", file=sys.stderr)
        return 3

    nots = sum(op == "not" for op, _, _ in gates)
    body = ", ".join(f"⟨.{op}, [{a}]⟩" if op == "not" else f"⟨.{op}, [{a}, {b}]⟩" for op, a, b in gates)
    name = row["module"]
    aux = name + "_aux"
    imports = "\n".join("import " + i for i in row["imports"])
    if mono:
        lemmas = ("theorem legal : PEqualNP.MetaComplexity.Monotone2 witness := by\n"
                  "  simp [PEqualNP.MetaComplexity.Monotone2, witness]\n")
        refine = f"  refine ⟨{aux}.witness, {aux}.legal, ?_, ?_, ?_⟩\n"
    elif max_not is not None:
        lemmas = ("theorem legal : PEqualNP.MetaComplexity.FanInTwo witness := by\n"
                  "  simp [PEqualNP.MetaComplexity.FanInTwo, witness]\n\n"
                  f"theorem fewNot : PEqualNP.NotBracket.notCount witness ≤ {max_not} := by decide\n")
        refine = f"  refine ⟨{aux}.witness, {aux}.legal, ?_, {aux}.fewNot, ?_, ?_⟩\n"
    else:
        lemmas = ("theorem legal : PEqualNP.MetaComplexity.FanInTwo witness := by\n"
                  "  simp [PEqualNP.MetaComplexity.FanInTwo, witness]\n")
        refine = f"  refine ⟨{aux}.witness, {aux}.legal, ?_, ?_, ?_⟩\n"

    lean = (f"{imports}\n\nnamespace {aux}\n\nopen PEqualNP.CircuitLowerBounds\n\n"
            f"def witness : Circuit :=\n  ⟨[{body}], {out_wire}⟩\n\n{lemmas}\nend {aux}\n\n"
            f"theorem {name} : {st} := by\n{refine}"
            "  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack\n"
            "    decide +kernel\n"
            "  · decide\n"
            "  · decide +kernel\n")
    os.makedirs(out, exist_ok=True)
    path = os.path.abspath(os.path.join(out, os.path.basename(row["file"])))
    open(path, "w").write(lean)
    print(f"src={src} gates={len(gates)} K={K} nots={nots} t={time.time() - t0:.2f}s", file=sys.stderr)
    print(f"OK {path} k=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
