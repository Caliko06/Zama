#!/usr/bin/env python3
"""Exact monotone (AND/OR, fan-in 2) circuit search for a 6-input table via kissat.
Usage: sat_witness.py HI LO K [SECONDS] -> prints and(a,b)/or(a,b) lines, nodes 0..5 = inputs, last gate = output."""
import itertools, subprocess, sys, tempfile

def solve(hi, lo, k, seconds=60):
    table = (hi << 32) | lo
    n = 6 + k
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    val = {}                      # val[node, x] for gate nodes
    for g in range(6, n):
        for x in range(64):
            val[g, x] = var()
    op = {g: var() for g in range(6, n)}          # true = OR
    sel = {g: {(i, j): var() for i, j in itertools.combinations(range(g), 2)} for g in range(6, n)}
    cl = []
    def lit(node, x):             # input nodes are constants
        if node < 6:
            return True if x >> node & 1 else False
        return val[node, x]
    def add(c):
        out = []
        for l in c:
            if l is True:
                return
            if l is False:
                continue
            out.append(l)
        cl.append(out)
    def neg(l):
        return (not l) if isinstance(l, bool) else -l
    for g in range(6, n):
        ss = list(sel[g].values())
        cl.append(ss)                                  # at least one pair
        for a, b in itertools.combinations(ss, 2):     # at most one pair
            cl.append([-a, -b])
        for (i, j), s in sel[g].items():
            for x in range(64):
                a, b, v = lit(i, x), lit(j, x), val[g, x]
                # OR: v <-> a|b ; AND: v <-> a&b
                add([-s, -op[g], neg(a), v]); add([-s, -op[g], neg(b), v]); add([-s, -op[g], -v, a, b])
                add([-s, op[g], -v, a]); add([-s, op[g], -v, b]); add([-s, op[g], neg(a), neg(b), v])
    for g in range(7, n):                              # adjacent independent gates in canonical (lex) order
        for p, sp in sel[g - 1].items():
            for q, sq in sel[g].items():
                if g - 1 not in q and q <= p:
                    cl.append([-sp, -sq])
    for g in range(6, n - 1):                          # every non-output gate is used later
        cl.append([s for h in range(g + 1, n) for (i, j), s in sel[h].items() if g in (i, j)])
    for x in range(64):
        cl.append([val[n - 1, x]] if table >> x & 1 else [-val[n - 1, x]])
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(f"p cnf {nv} {len(cl)}\n")
        f.writelines(" ".join(map(str, c)) + " 0\n" for c in cl)
        path = f.name
    r = subprocess.run(["kissat", "-q", f"--time={seconds}", path], capture_output=True, text=True)
    if r.returncode != 10:
        return None
    true = {int(t) for line in r.stdout.splitlines() if line.startswith("v") for t in line.split()[1:] if int(t) > 0}
    gates = []
    for g in range(6, n):
        (i, j), = [p for p, s in sel[g].items() if s in true]
        gates.append(("or" if op[g] in true else "and", i, j))
    return gates

if __name__ == "__main__":
    hi, lo, k = map(int, sys.argv[1:4])
    gates = solve(hi, lo, k, int(sys.argv[4]) if len(sys.argv) > 4 else 60)
    if not gates:
        sys.exit(1)
    for o, a, b in gates:
        print(f"{o}({a},{b})")
