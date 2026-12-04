#!/usr/bin/env python3
"""optgen_sat.py <row.json> <out_dir>: "An optimal N-gate circuit [of depth at most D] for six-input table T [with at most K NOT gates]".

Fast path: ra/cgp6_fast (or cgp6_notcap) for up to OPT_CGP_T (default 2s).
Exact path: Kissat SAT synthesis with factored operand selectors (O(w) clauses per gate),
            strict operand ordering j < k for commutative gates, dead-gate elimination
            (every non-output gate used by >= 1 later gate), adjacent max-input
            symmetry breaking, no double-NOTs, cone-of-influence depth bound (depth <= D-1
            for non-output gates), and exact Sinz sequential counter for notCount <= K.

Prints `OK <path> k=0`; exit 2 = statement shape not handled, 3 = no circuit found in time.
"""
import json, os, re, subprocess, sys, tempfile, time


def parse(st):
    m = re.search(r"C\.size = (\d+)", st)
    t = re.search(r"\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)", st)
    if not (m and t and "FanInTwo C" in st and "ReadsBack 6 C" in st and "List.ofFn x" in st):
        return None
    d = re.search(r"C\.depth 6 ≤ (\d+)", st)
    k = re.search(r"notCount C ≤ (\d+)", st)
    known = len(re.findall(
        r"FanInTwo C|ReadsBack 6 C|C\.size = \d+|C\.depth 6 ≤ \d+|notCount C ≤ \d+", st
    )) + 1
    if st.count("∧") + 1 != known:
        return None
    return int(m.group(1)), int(t.group(1)), int(d.group(1)) if d else None, int(k.group(1)) if k else None, known


class CNF:
    def __init__(self):
        self.n = 0
        self.cl = []

    def v(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        out = []
        for l in lits:
            if l is True:
                return
            if l is False:
                continue
            out.append(l)
        self.cl.append(out)


def neg(l):
    return (not l) if isinstance(l, bool) else -l


def exactly_one_with_prefix(f, w):
    """Allocate w selector vars and w exact prefix vars p[m] = OR_{j <= m} sel[j]."""
    sel = [f.v() for _ in range(w)]
    pref = [f.v() for _ in range(w)]
    f.add(-sel[0], pref[0])
    f.add(-pref[0], sel[0])
    for j in range(1, w):
        f.add(-pref[j - 1], pref[j])
        f.add(-sel[j], pref[j])
        f.add(-sel[j], -pref[j - 1])
        f.add(-pref[j], pref[j - 1], sel[j])
    f.add(pref[w - 1])
    return sel, pref


def solve_sat(N, T, D, K, tlim, no_dead=True):
    if N <= 0 or tlim <= 0:
        return None
    if K == 0:
        pass
    f = CNF()
    W = 6 + N
    x = [[bool((t >> w) & 1) for t in range(64)] for w in range(6)]
    for i in range(N):
        if i == N - 1:
            x.append([bool((T >> t) & 1) for t in range(64)])
        else:
            x.append([f.v() for _ in range(64)])

    dep = [[False] * (D + 2) for _ in range(6)] if D is not None else None
    ops = []
    in1s, p1s = [], []
    in2s, p2s = [], []

    for i in range(N):
        w = 6 + i
        a, o, nt = f.v(), f.v(), f.v()
        ops.append((a, o, nt))
        f.add(a, o, nt)
        f.add(-a, -o)
        f.add(-a, -nt)
        f.add(-o, -nt)
        if K == 0:
            f.add(-nt)

        in1, p1 = exactly_one_with_prefix(f, w)
        in2, p2 = exactly_one_with_prefix(f, w)
        in1s.append(in1)
        p1s.append(p1)
        in2s.append(in2)
        p2s.append(p2)

        # For NOT gates, pin dummy in2 to wire 0; for binary gates, enforce strict in1 < in2.
        f.add(-nt, in2[0])
        f.add(nt, -in2[0])
        for m in range(1, w):
            f.add(nt, -p2[m], p1[m - 1])

        # Forbid immediate double-NOT: NOT(NOT(z))
        for m in range(i):
            f.add(-nt, -in1[6 + m], -ops[m][2])

        # Operand value muxes + gate semantics on all 64 inputs
        v1 = [f.v() for _ in range(64)]
        v2 = [f.v() for _ in range(64)]
        for j in range(w):
            s1, s2 = in1[j], in2[j]
            xj = x[j]
            for t in range(64):
                f.add(-s1, -v1[t], xj[t])
                f.add(-s1, v1[t], neg(xj[t]))
                f.add(-s2, -v2[t], xj[t])
                f.add(-s2, v2[t], neg(xj[t]))

        xw = x[w]
        for t in range(64):
            f.add(-a, neg(xw[t]), v1[t])
            f.add(-a, neg(xw[t]), v2[t])
            f.add(-a, xw[t], -v1[t], -v2[t])
            f.add(-o, xw[t], -v1[t])
            f.add(-o, xw[t], -v2[t])
            f.add(-o, neg(xw[t]), v1[t], v2[t])
            f.add(-nt, xw[t], v1[t])
            f.add(-nt, neg(xw[t]), -v1[t])

        # Depth constraints: dep[w][l] means depth(w) >= l
        if D is not None:
            g = [False] + [f.v() for _ in range(D + 1)]
            dep.append(g)
            f.add(g[1])
            f.add(-g[D + 1])
            if no_dead and i < N - 1:
                f.add(-g[D])
            for j in range(6, w):
                dj = dep[j]
                s1, s2 = in1[j], in2[j]
                for l in range(1, D + 1):
                    f.add(-s1, -dj[l], g[l + 1])
                    f.add(-s2, -dj[l], g[l + 1])

    if no_dead:
        # Every non-output gate must be used by at least one later gate
        for i in range(N - 1):
            w = 6 + i
            f.add(*([in1s[m][w] for m in range(i + 1, N)] + [in2s[m][w] for m in range(i + 1, N)]))

        # Symmetry breaking: max_in(i) <= max_in(i+1) for i < N - 2
        for i in range(N - 2):
            nt_i = ops[i][2]
            nt_nxt = ops[i + 1][2]
            for m in range(6 + i):
                # max_in(i+1) <= m => max_in(i) <= m
                f.add(nt_i, nt_nxt, -p2s[i + 1][m], p2s[i][m])
                f.add(nt_i, -nt_nxt, -p1s[i + 1][m], p2s[i][m])
                f.add(-nt_i, nt_nxt, -p2s[i + 1][m], p1s[i][m])
                f.add(-nt_i, -nt_nxt, -p1s[i + 1][m], p1s[i][m])

        # Non-constant and pairwise-distinct intermediate wire functions
        for i in range(N - 1):
            w = 6 + i
            f.add(*x[w])
            f.add(*[-v for v in x[w]])
            for j in range(w):
                diffs = []
                for t in range(64):
                    if isinstance(x[j][t], bool):
                        diffs.append(-x[w][t] if x[j][t] else x[w][t])
                    else:
                        d = f.v()
                        diffs.append(d)
                        f.add(-d, x[w][t], x[j][t])
                        f.add(-d, -x[w][t], -x[j][t])
                f.add(*diffs)

    # Sequential counter for at most K NOT gates (fixed Sinz encoding: K columns 0..K-1)
    if K is not None and K > 0 and N > K:
        nts = [o[2] for o in ops]
        r = [[f.v() for _ in range(K)] for _ in nts]
        for i, n_ in enumerate(nts):
            f.add(-n_, r[i][0])
            if i:
                for c in range(K):
                    f.add(-r[i - 1][c], r[i][c])
                for c in range(K - 1):
                    f.add(-n_, -r[i - 1][c], r[i][c + 1])
                f.add(-n_, -r[i - 1][K - 1])

    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as h:
        h.write(f"p cnf {f.n} {len(f.cl)}\n")
        h.write("".join(" ".join(map(str, c)) + " 0\n" for c in f.cl))
        path = h.name
    try:
        t_sec = max(1, int(round(tlim)))
        out = subprocess.run(["kissat", "-q", "--sat", f"--time={t_sec}", path], capture_output=True, text=True).stdout
    finally:
        os.unlink(path)

    if "s UNSATISFIABLE" in out:
        return "UNSAT"
    if "s SATISFIABLE" not in out:
        return None
    val = {int(z) for l in out.splitlines() if l.startswith("v ") for z in l[2:].split() if int(z) > 0}
    gates = []
    for i in range(N):
        a, o, nt = ops[i]
        op = "and" if a in val else "or" if o in val else "not"
        j = next(idx for idx, v in enumerate(in1s[i]) if v in val)
        if op == "not":
            gates.append((op, (j,)))
        else:
            k = next(idx for idx, v in enumerate(in2s[i]) if v in val)
            gates.append((op, (j, k)))
    return gates


def solve(N, T, D, K, tlim):
    t0 = time.time()
    res = solve_sat(N, T, D, K, tlim, no_dead=True)
    if res == "UNSAT":
        rem = tlim - (time.time() - t0)
        if rem > 0.5:
            res = solve_sat(N, T, D, K, rem, no_dead=False)
            return None if res == "UNSAT" else res
        return None
    return res


def cgp(N, T, D, K, tlim):
    """ra/cgp6_fast (or cgp6_notcap) over seeds until a circuit meets bounds."""
    t0 = time.time()
    seed = 1 + (T & 0xFFFF)
    bin_name = "cgp6_fast" if K is None else "cgp6_notcap"
    exe = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ra", bin_name)
    if not os.path.exists(exe):
        return None
    while time.time() - t0 < tlim:
        r = subprocess.run(
            [exe, str(T), str(N), "2", "8", str(seed)] + ([] if K is None else [str(K)]),
            capture_output=True, text=True,
        ).stdout.split()
        seed += 7919
        if not r:
            continue
        n = int(r[0])
        g = [("and", "or", "not")[int(r[1 + 3 * j])] for j in range(n)]
        gates = [
            (g[j], (int(r[2 + 3 * j]),) if g[j] == "not" else (int(r[2 + 3 * j]), int(r[3 + 3 * j])))
            for j in range(n)
        ]
        if check(gates, T, D, K):
            return gates
    return None


def check(gates, T, D, K):
    if K is not None and sum(op == "not" for op, _ in gates) > K:
        return False
    dp = [0] * 6
    for op, ins in gates:
        dp.append(max(dp[i] for i in ins) + 1)
    if D is not None and dp[-1] > D:
        return False
    for t in range(64):
        w = [bool((t >> i) & 1) for i in range(6)]
        for op, ins in gates:
            w.append(
                all(w[i] for i in ins) if op == "and"
                else any(w[i] for i in ins) if op == "or"
                else not w[ins[0]]
            )
        if w[-1] != bool((T >> t) & 1):
            return False
    return True


def main():
    row = json.load(open(sys.argv[1]))
    g = (row.get("gaps") or [None])[0] or row.get("gap") or row
    out = sys.argv[2]
    p = parse(g["statement"])
    if not p:
        print("SKIP: statement shape not handled")
        sys.exit(2)
    N, T, D, K, nconj = p
    cgp_t = float(os.environ.get("OPT_CGP_T", "2"))
    sat_t = float(os.environ.get("OPT_T", "25"))
    gates = cgp(N, T, D, K, cgp_t)
    if not gates:
        gates = solve(N, T, D, K, sat_t)
    if not gates or not check(gates, T, D, K):
        print(f"FAIL no {N}-gate circuit found (D={D} K={K})")
        sys.exit(3)
    out_w = 5 + len(gates)
    gates = gates + [("and", (0, 1))] * (N - len(gates))
    mod = g["module"]
    ns = mod
    name = mod.rsplit(".", 1)[-1]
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
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, f"{name}.lean")
    open(path, "w").write(src)
    print(f"OK {path} k=0")


if __name__ == "__main__":
    main()
