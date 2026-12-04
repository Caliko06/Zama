#!/usr/bin/env python3
"""opt6sat.py: exact synthesis of six-input AND/OR/NOT circuits with a depth or NOT bound.

Statement shape (pequalnp `optimal6` family):

    ∃ C : Circuit, FanInTwo C ∧ ReadsBack 6 C ∧ C.size = N
      [∧ C.depth 6 ≤ D] [∧ notCount C ≤ K] ∧ ∀ x, C.eval (ofFn x) = T.testBit (tableIndex x)

SEMANTICS (taken verbatim from the pinned Lean, `Defs/CircuitLowerBounds.lean` and
`Defs/NestedCoverCircuit.lean`):

* wire `i < 6` is input `x i`; gate `j` produces wire `6 + j`; `Circuit.eval` reads
  `C.output`, which is any `Nat` (an index past the end reads `false`);
* `GateOp.eval .not l = !(l.headD false)`: only the FIRST operand carries the value, but
  `Circuit.depths` takes the `max` over ALL operands, so a NOT gate's second operand does
  change its depth. `FanInTwo` allows `inputs.length ≤ 2`, i.e. 0, 1 or 2 operands;
* `Circuit.depths` gives inputs depth 0 and a gate `max{0} ∪ {depth of its operands} + 1`
  (missing wires read depth 0); `Circuit.depth C n = (C.depths n).getD C.output 0`;
* `Circuit.size C = C.gates.length`, and every gate counts, NOT and constant gates included;
* `notCount C` counts gates whose op is `.not`.

The CNF below is SOUND and COMPLETE for that statement (see the four normalisations at the
end of this docstring). It is deliberately free of the three unsound shortcuts the previous
encoder used, each of which silently deleted real witnesses: dead-gate elimination, the
pairwise-distinct-intermediate-functions cut, and `max_in(i) ≤ max_in(i+1)` symmetry
breaking over gates whose order is semantically significant.

Two normalisations are applied, both provably reachability preserving:
  1. every gate is a two-operand gate `(j, k)` with `j, k < 6 + i` and either may equal the
     other. `and[j,j]`/`or[j,j]` is the one-input gate `and[j]`/`or[j]`, and `not[j,j]` is
     `not[j]`; leaving the second operand free also covers `not[j,k]`, whose only effect is
     a deeper depth;
  2. gates with no operand (`and[] = true`, `or[] = false`) are omitted. A constant wire can
     be propagated away (`and t y = y`, `or f y = y`, `and f y = f`, `or t y = t`) and each
     step deletes a gate, so a circuit with constants shrinks to one without them at no
     larger depth; the exact-size requirement is then met again by a dead gate, which the
     encoding already allows.
`C.output` is a free selector over the `6 + N` real wires, so dead gates after the output and
shorter useful circuits padded with dead gates are both representable.
"""

import itertools
import os
import re
import subprocess
import tempfile
import time

NI = 6
NT = 64

__all__ = ["solve_sat", "check", "eval_witness", "depths", "cgp", "parse_statement"]


class CNF:
    __slots__ = ("n", "cl")

    def __init__(self):
        self.n = 0
        self.cl = []

    def v(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        out = []
        for lit in lits:
            if lit is True:
                return
            if lit is False:
                continue
            if lit == 0:
                raise AssertionError("literal 0: boolean leaked into a clause")
            out.append(lit)
        self.cl.append(out)


def _neg(lit):
    if lit is True:
        return False
    if lit is False:
        return True
    return -lit


def _exactly_one(f, width):
    sel = [f.v() for _ in range(width)]
    f.add(*sel)
    for a in range(width):
        for b in range(a + 1, width):
            f.add(-sel[a], -sel[b])
    return sel


def _target_bits(T):
    return [bool((T >> t) & 1) for t in range(NT)]


def solve_sat(N, T, D=None, K=None, tlim=60, solver="cadical"):
    """Return ('UNSAT' | None | ([ (op, (in...)) ], output_wire)). `None` means unknown (timeout)."""
    if N is None or N <= 0 or tlim <= 0:
        return None
    f = CNF()
    W = NI + N
    # X[w][t] is the value of wire w on assignment t. Input wires: bit i of t, exactly Lean's
    # tableIndex (bit i of the index is `x i`).
    X = [[bool((t >> i) & 1) for t in range(NT)] for i in range(NI)]
    for _ in range(N):
        X.append([f.v() for _ in range(NT)])

    dep = [[False] * (D + 2) for _ in range(NI)] if D is not None else None
    gates = []
    for i in range(N):
        w = NI + i
        a, o, nt = f.v(), f.v(), f.v()
        f.add(a, o, nt)
        f.add(-a, -o)
        f.add(-a, -nt)
        f.add(-o, -nt)
        in1, in2 = _exactly_one(f, w), _exactly_one(f, w)
        v1 = [f.v() for _ in range(NT)]
        v2 = [f.v() for _ in range(NT)]
        for j in range(w):
            xj = X[j]
            s1, s2 = in1[j], in2[j]
            for t in range(NT):
                f.add(-s1, -v1[t], xj[t])
                f.add(-s1, v1[t], _neg(xj[t]))
                f.add(-s2, -v2[t], xj[t])
                f.add(-s2, v2[t], _neg(xj[t]))
        xw = X[w]
        for t in range(NT):
            f.add(-a, -xw[t], v1[t])
            f.add(-a, -xw[t], v2[t])
            f.add(-a, xw[t], -v1[t], -v2[t])
            f.add(-o, xw[t], -v1[t])
            f.add(-o, xw[t], -v2[t])
            f.add(-o, -xw[t], v1[t], v2[t])
            f.add(-nt, xw[t], v1[t])
            f.add(-nt, -xw[t], -v1[t])
        g = None
        if D is not None:
            g = [False] + [f.v() for _ in range(D + 1)]
            dep.append(g)
            f.add(g[1])
            for j in range(NI, w):
                dj = dep[j]
                for l in range(1, D + 1):
                    if dj[l] is False:
                        continue
                    f.add(-in1[j], -dj[l], g[l + 1])
                    f.add(-in2[j], -dj[l], g[l + 1])
        gates.append((a, o, nt, in1, in2, w, g))

    out_sel = _exactly_one(f, W)
    tgt = _target_bits(T)
    for j in range(W):
        if D is not None:
            f.add(-out_sel[j], _neg(dep[j][D + 1]))
        for t in range(NT):
            f.add(-out_sel[j], X[j][t] if tgt[t] else _neg(X[j][t]))
    if K is not None and K < len(gates):
        # at most K NOT gates: forbid every (K+1)-subset (N <= 12 keeps this tiny)
        for comb in itertools.combinations([g[2] for g in gates], K + 1):
            f.add(*[-c for c in comb])

    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as h:
        h.write("p cnf %d %d\n" % (f.n, len(f.cl)))
        h.write("".join(" ".join(map(str, c)) + " 0\n" for c in f.cl))
        path = h.name
    try:
        if solver == "kissat":
            cmd = ["kissat", "-q", "--sat", "--time=%d" % max(1, int(tlim)), path]
        elif solver == "cadical":
            cmd = ["cadical", "-q", "-t", str(max(1, int(tlim))), path]
        else:
            raise ValueError("unknown solver %r" % solver)
        proc = subprocess.run(cmd, capture_output=True, text=True)
    finally:
        os.unlink(path)
    txt = proc.stdout
    if "s UNSATISFIABLE" in txt:
        return "UNSAT"
    if "s SATISFIABLE" not in txt:
        return None
    val = {int(z) for line in txt.splitlines() if line.startswith("v ")
           for z in line[2:].split() if int(z) > 0}
    bad = [c for c in f.cl if not any((l > 0) == (abs(l) in val) for l in c)]
    if bad:
        raise AssertionError("model does not satisfy the encoder: %r" % bad[:3])
    res = []
    for a, o, nt, in1, in2, w, _g in gates:
        op = "and" if a in val else "or" if o in val else "not"
        j1 = next(j for j in range(w) if in1[j] in val)
        if op == "not":
            res.append((op, (j1,)))
        else:
            j2 = next(j for j in range(w) if in2[j] in val)
            res.append((op, (j1, j2)))
    return res, next(j for j in range(W) if out_sel[j] in val)


def depths(gates):
    """Lean's `Circuit.depths` on 6 inputs: inputs 0, then one entry per gate."""
    d = [0] * NI
    for _op, ins in gates:
        d.append(max([d[i] for i in ins] + [0]) + 1)
    return d


def eval_witness(gates, out, t):
    w = [bool((t >> i) & 1) for i in range(NI)]
    for op, ins in gates:
        if op == "and":
            w.append(all(w[i] for i in ins))
        elif op == "or":
            w.append(any(w[i] for i in ins))
        else:
            w.append(not w[ins[0]])
    return w[out] if out < len(w) else False


def check(gates, out, T, N, D=None, K=None):
    """Full re-check of a witness against Lean's definitions. Returns None or a reason string."""
    if gates is None:
        return "no witness"
    if len(gates) != N:
        return "size %d != %d" % (len(gates), N)
    for i, (op, ins) in enumerate(gates):
        if op not in ("and", "or", "not"):
            return "op %r" % (op,)
        if len(ins) > 2:
            return "fan-in %d > 2 at gate %d" % (len(ins), i)
        for j in ins:
            if not isinstance(j, int) or j < 0 or j >= NI + i:
                return "readsback at gate %d: wire %r" % (i, j)
    if K is not None and sum(op == "not" for op, _ in gates) > K:
        return "notCount > %d" % K
    d = depths(gates)
    if D is not None and (d[out] if out < len(d) else 0) > D:
        return "depth %d > %d" % (d[out], D)
    for t in range(NT):
        if eval_witness(gates, out, t) != bool((T >> t) & 1):
            return "eval mismatch at %d" % t
    return None


def cgp(N, T, D, K, tlim, here=None):
    """Heuristic fast path: CGP over seeds; accepts only circuits that pass `check`."""
    here = here or os.path.dirname(os.path.abspath(__file__))
    exe = os.path.join(here, "ra", "cgp6_fast" if K is None else "cgp6_notcap")
    if not os.path.exists(exe) or tlim <= 0:
        return None
    t0 = time.time()
    seed = 1 + (T & 0xFFFF)
    while time.time() - t0 < tlim:
        args = [exe, str(T), str(N), "2", "8", str(seed)] + ([] if K is None else [str(K)])
        txt = subprocess.run(args, capture_output=True, text=True).stdout.split()
        seed += 7919
        if not txt:
            continue
        n = int(txt[0])
        ops = [("and", "or", "not")[int(txt[1 + 3 * j])] for j in range(n)]
        gates = [(ops[j], (int(txt[2 + 3 * j]),) if ops[j] == "not"
                  else (int(txt[2 + 3 * j]), int(txt[3 + 3 * j]))) for j in range(n)]
        if len(gates) == N and check(gates, NI + N - 1, T, N, D, K) is None:
            return gates, NI + N - 1
    return None


def parse_statement(st):
    """(N, T, D, K, nconj) for the `optimal6` statement shape, else None."""
    m = re.search(r"C\.size = (\d+)", st)
    t = re.search(r"\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)", st)
    if not (m and t and "FanInTwo C" in st and "ReadsBack 6 C" in st and "List.ofFn x" in st):
        return None
    d = re.search(r"C\.depth 6 ≤ (\d+)", st)
    k = re.search(r"notCount C ≤ (\d+)", st)
    known = len(re.findall(
        r"FanInTwo C|ReadsBack 6 C|C\.size = \d+|C\.depth 6 ≤ \d+|notCount C ≤ \d+", st)) + 1
    if st.count("∧") + 1 != known:
        return None   # a conjunct this encoder does not model
    return (int(m.group(1)), int(t.group(1)),
            int(d.group(1)) if d else None, int(k.group(1)) if k else None, known)
