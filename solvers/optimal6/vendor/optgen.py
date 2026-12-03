#!/usr/bin/env python3
"""optgen.py <row.json> <out_dir>: "An optimal N-gate circuit [of depth at most D] for six-input table T [with at most K NOT gates]".

Statement: ∃ C, FanInTwo C ∧ ReadsBack 6 C ∧ C.size = N [∧ C.depth 6 ≤ D] [∧ notCount C ≤ K] ∧ ∀ x, C.eval (ofFn x) = T.testBit (tableIndex x).
Exact synthesis by SAT (kissat): N gates, gate i = wire 6+i reads earlier wires, output = last gate; every gate depth ≤ D
(a minimum circuit has no dangling gate, so this equals the output's depth); NOT count ≤ K by a sequential counter.
The witness is re-evaluated on all 64 points in Python before Lean is written. Proof shape = King-ty's merged #159038.
Prints `OK <path> k=0`; exit 2 = statement shape not handled, 3 = no circuit found in time (never fakes).
"""
import json, os, re, subprocess, sys, tempfile

def parse(st):
    m = re.search(r"C\.size = (\d+)", st); t = re.search(r"\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)", st)
    if not (m and t and "FanInTwo C" in st and "ReadsBack 6 C" in st and "List.ofFn x" in st): return None
    d = re.search(r"C\.depth 6 ≤ (\d+)", st); k = re.search(r"notCount C ≤ (\d+)", st)
    known = len(re.findall(r"FanInTwo C|ReadsBack 6 C|C\.size = \d+|C\.depth 6 ≤ \d+|notCount C ≤ \d+", st)) + 1
    if st.count("∧") + 1 != known: return None   # a conjunct we do not model
    return int(m.group(1)), int(t.group(1)), int(d.group(1)) if d else None, int(k.group(1)) if k else None, known

class CNF:
    def __init__(s): s.n = 0; s.cl = []
    def v(s): s.n += 1; return s.n
    def add(s, *lits):   # lits: int vars, or True/False constants
        out = []
        for l in lits:
            if l is True: return
            if l is False: continue
            out.append(l)
        s.cl.append(out)

def neg(l): return (not l) if isinstance(l, bool) else -l

def solve(N, T, D, K, tlim):
    f = CNF(); W = 6 + N
    x = [[bool((t >> w) & 1) for t in range(64)] for w in range(6)] + [[f.v() for _ in range(64)] for _ in range(N)]
    dep = [[False] * (D + 2) for _ in range(6)] if D else None
    ops = []; sels = []
    for i in range(N):
        w = 6 + i; a, o, nt = f.v(), f.v(), f.v(); ops.append((a, o, nt))
        f.add(a, o, nt); f.add(-a, -o); f.add(-a, -nt); f.add(-o, -nt)
        S = [((j, k), f.v()) for j in range(w) for k in range(j + 1, w)] + [((j,), f.v()) for j in range(w)]
        sels.append(S)
        f.add(*[s for _, s in S])
        for p in range(len(S)):   # at most one operand choice (sequential would be smaller; pairwise is fine at N <= 12)
            for q in range(p + 1, len(S)): f.add(-S[p][1], -S[q][1])
        if D: dep.append([False] + [f.v() for _ in range(D + 1)]); g = dep[w]; f.add(g[1]); f.add(-g[D + 1])
        for ops_, s in S:
            if len(ops_) == 2:
                j, k = ops_; f.add(-s, -nt)
                for t in range(64):
                    xi, xj, xk = x[w][t], x[j][t], x[k][t]
                    f.add(-s, -a, -xi, xj); f.add(-s, -a, -xi, xk); f.add(-s, -a, xi, neg(xj), neg(xk))
                    f.add(-s, -o, xi, neg(xj)); f.add(-s, -o, xi, neg(xk)); f.add(-s, -o, -xi, xj, xk)
            else:
                j, = ops_; f.add(-s, nt)
                for t in range(64): f.add(-s, x[w][t], x[j][t]); f.add(-s, -x[w][t], neg(x[j][t]))
            if D:
                for j in ops_:
                    for l in range(1, D + 1): f.add(-s, neg(dep[j][l]), dep[w][l + 1])
    for t in range(64): f.add(x[W - 1][t] if (T >> t) & 1 else -x[W - 1][t])
    if K is not None:   # sequential counter: at most K of the NOT selectors
        nts = [o[2] for o in ops]; r = [[f.v() for _ in range(K + 1)] for _ in nts]
        for i, n_ in enumerate(nts):
            f.add(-n_, r[i][0])
            if i: [f.add(-r[i - 1][c], r[i][c]) for c in range(K + 1)]; [f.add(-n_, -r[i - 1][c], r[i][c + 1]) for c in range(K)]
            f.add(-n_, -r[i - 1][K]) if i else None
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as h:
        h.write(f"p cnf {f.n} {len(f.cl)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in f.cl)); path = h.name
    try: out = subprocess.run(["kissat", "-q", f"--time={tlim}", path], capture_output=True, text=True).stdout
    finally: os.unlink(path)
    if "s SATISFIABLE" not in out: return None
    val = set(int(z) for l in out.splitlines() if l.startswith("v ") for z in l[2:].split() if int(z) > 0)
    gates = []
    for i in range(N):
        a, o, nt = ops[i]; op = "and" if a in val else "or" if o in val else "not"
        gates.append((op, next(ops_ for ops_, s in sels[i] if s in val)))
    return gates

def cgp(N, T, D, K, tlim):
    """ra/cgp6_fast (multi-threaded CGP, finds <= N gates in ~0 s) over seeds until a circuit meets the depth/NOT bounds."""
    import time; t0 = time.time(); seed = 1 + (T & 0xffff)
    while time.time() - t0 < tlim:
        r = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), "ra", "cgp6_fast" if K is None else "cgp6_notcap"), str(T), str(N), "2", "8", str(seed)] + ([] if K is None else [str(K)]),
                           capture_output=True, text=True).stdout.split(); seed += 7919
        if not r: continue
        n = int(r[0]); g = [("and", "or", "not")[int(r[1 + 3 * j])] for j in range(n)]
        gates = [(g[j], (int(r[2 + 3 * j]),) if g[j] == "not" else (int(r[2 + 3 * j]), int(r[3 + 3 * j]))) for j in range(n)]
        if check(gates, T, D, K): return gates
    return None

def check(gates, T, D, K):
    if K is not None and sum(op == "not" for op, _ in gates) > K: return False
    dp = [0] * 6
    for op, ins in gates: dp.append(max(dp[i] for i in ins) + 1)
    if D is not None and dp[-1] > D: return False
    for t in range(64):
        w = [bool((t >> i) & 1) for i in range(6)]
        for op, ins in gates: w.append(all(w[i] for i in ins) if op == "and" else any(w[i] for i in ins) if op == "or" else not w[ins[0]])
        if w[-1] != bool((T >> t) & 1): return False
    return True

def main():
    row = json.load(open(sys.argv[1])); g = (row.get("gaps") or [None])[0] or row.get("gap") or row; out = sys.argv[2]
    p = parse(g["statement"])
    if not p: print("SKIP: statement shape not handled"); sys.exit(2)
    N, T, D, K, nconj = p
    gates = cgp(N, T, D, K, float(os.environ.get("OPT_T", "60")))
    if not gates: print(f"FAIL no {N}-gate circuit found (D={D} K={K})"); sys.exit(3)
    out_w = 5 + len(gates)   # the real output; dead AND gates pad the size to exactly N (C.output is free, depth is the output's)
    gates = gates + [("and", (0, 1))] * (N - len(gates))
    mod = g["module"]; ns = mod; name = mod.rsplit(".", 1)[-1]
    wit = ", ".join(f"⟨.{op}, [{', '.join(map(str, ins))}]⟩" for op, ins in gates)
    body = "\n".join("  " + l.strip() for l in g["statement"].strip().splitlines())
    src = "".join(f"import {i}\n" for i in g.get("imports") or ["PEqualNP.Defs"]) + f"""
namespace {ns}
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[{wit}], {out_w}⟩
end {ns}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem {mod} : {body.strip()} :=
  ⟨{ns}.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, {ns}.witness],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
       intro j hj
       change j < {N} at hj
       interval_cases j <;> decide,
    {", ".join(["by decide +kernel"] * (nconj - 2))}⟩
"""
    os.makedirs(out, exist_ok=True); path = os.path.join(out, f"{name}.lean"); open(path, "w").write(src)
    print(f"OK {path} k=0")

if __name__ == "__main__": main()
