#!/usr/bin/env python3
"""ub6sat.py: SAT witness search for six-by-six one-hot circuits, split by the pure-segment normal form.

On the 36 one-hot points a gate whose operands are all row wires is a row wire (a set of rows), likewise for
columns, so any circuit reorders to [row segment p gates][column segment q gates][mixed segment m gates].
Mixed gates never read two wires of the same pure family. Each (p, q) split is its own small CNF; the splits
run as a kissat portfolio and the first SAT wins. max_not None = monotone (AND/OR), else at most max_not NOTs.
solve(T, K, max_not, tlim, jobs) -> list of (op, a, b|None) in Lean wire numbering (rows 0..5, cols 6..11,
gates 12..) or None.
"""
import os, subprocess, tempfile, time

FULL = (1 << 36) - 1
TREE = os.environ.get("UB6_TREE", "0") == "1"
INP = [0x3f << (6 * i) for i in range(6)] + [0x41041041 << j for j in range(6)]


class F:
    def __init__(self):
        self.n = 0; self.cl = []

    def new(self):
        self.n += 1; return self.n

    def one(self, v):
        self.cl.append(list(v))
        for p in range(len(v)):
            for q in range(p + 1, len(v)):
                self.cl.append([-v[p], -v[q]])


def build(T, p, q, m, max_not):
    f = F(); cl = f.cl
    # wires: kind 'r' (6 values by row), 'c' (6 by column), 'x' (36 by point); value = list of literal|bool
    wires = []
    for i in range(6): wires.append(('r', [r == i for r in range(6)]))
    rows_end = None
    gates = []   # (out wire idx, u onehot, v onehot, (g0,g1,g2), allowed src list)

    def val(w, t):  # literal or bool of wire w at point t = 6r + c
        k, vals = wires[w]
        return vals[t // 6] if k == 'r' else vals[t % 6] if k == 'c' else vals[t]

    def npts(k):
        return 6 if k in 'rc' else 36

    def ptmap(k, s):  # representative point for slot s of kind k
        return 6 * s if k == 'r' else s if k == 'c' else s

    def lit_eq(z, y):  # clauses z <-> y (y literal or bool), returns list of 2-literal patterns
        return y

    def add_gate(kind, src, allow_not, forbid_pairs):
        u = [f.new() for _ in src]; v = [f.new() for _ in src]
        f.one(u); f.one(v)
        if max_not is None or not allow_not:
            g0 = f.new(); g1 = -g0; g2 = None
        else:
            g0, g1, g2 = f.new(), f.new(), f.new(); f.one([g0, g1, g2])
        for j in range(len(src)):
            for l in range(j + 1):
                cl.append([-u[j], -v[l]] + ([g2] if g2 else []))
            if g2: cl.append([-g2, -u[j], v[j]])
        for (j, l) in forbid_pairs:   # positions in src that may not be read together by a binary gate
            cl.append([-u[j], -v[l]] + ([g2] if g2 else []))
            cl.append([-u[l], -v[j]] + ([g2] if g2 else []))
        n = npts(kind)
        xs = [f.new() for _ in range(n)]
        for s in range(n):
            t = ptmap(kind, s)
            A, B, X = f.new(), f.new(), xs[s]
            for j, w in enumerate(src):
                y = val(w, t)
                for sel, P in ((u[j], A), (v[j], B)):
                    if y is True: cl.append([-sel, P])
                    elif y is False: cl.append([-sel, -P])
                    else: cl.append([-sel, -y, P]); cl.append([-sel, y, -P])
            cl.extend([[-g0, -X, A], [-g0, -X, B], [-g0, -A, -B, X],
                       [-g1, -A, X], [-g1, -B, X], [-g1, -X, A, B]])
            if g2: cl.extend([[-g2, -X, -A], [-g2, X, A]])
        if kind == 'x' and os.environ.get("UB6_SSV", "0") == "1":
            # redundant pair-selection view: s_jl <-> (u_j and v_l), with direct value clauses (stronger propagation)
            fb = set(forbid_pairs)
            for l in range(len(src)):
                for j in range(l):
                    if (l, j) in fb or (j, l) in fb:
                        continue
                    sv = f.new()
                    cl.extend([[-sv, u[j]], [-sv, v[l]], [sv, -u[j], -v[l]]])
                    for t in range(36):
                        yj, yl, X = val(src[j], t), val(src[l], t), xs[t]
                        for c in ([-g0, -X, yj], [-g0, -X, yl], [-g0, ('n', yj), ('n', yl), X],
                                  [-g1, ('n', yj), X], [-g1, ('n', yl), X], [-g1, -X, yj, yl]):
                            out = [-sv]; sat = False
                            for z in c:
                                if isinstance(z, tuple):
                                    z = (not z[1]) if isinstance(z[1], bool) else -z[1]
                                if z is True: sat = True; break
                                if z is False: continue
                                out.append(z)
                            if not sat: cl.append(out)
        wires.append((kind, xs))
        gates.append((len(wires) - 1, u, v, (g0, g1, g2), list(src)))

    # row segment, column segment, mixed segment
    for i in range(p):
        add_gate('r', list(range(len(wires))), True, [])
    nrow = len(wires)
    for i in range(6): wires.append(('c', [c == i for c in range(6)]))
    for i in range(q):
        add_gate('c', list(range(nrow, len(wires))), True, [])
    npure = len(wires)
    for i in range(m):
        src = list(range(len(wires)))
        fam = lambda w: 'r' if w < nrow else 'c' if w < npure else 'x'
        forbid = [(a, b) for a in range(len(src)) for b in range(a) if fam(a) == fam(b) != 'x']
        add_gate('x', src, True, forbid)
        if max_not is not None:  # a NOT in the mixed segment reads a mixed wire
            g2 = gates[-1][3][2]
            if g2:
                u = gates[-1][1]
                for j in range(npure): cl.append([-g2, -u[j]])
    out = wires[-1][1]
    for t in range(36):
        cl.append([out[t] if (T >> t) & 1 else -out[t]])
    W = len(wires)
    # every gate except the output is read later
    reads = {g[0]: [] for g in gates}
    for (ow, u, v, ops, src) in gates:
        for j, w in enumerate(src):
            if w in reads: reads[w] += [u[j], v[j]]
    for (ow, *_r) in gates[:-1]:
        cl.append(reads[ow])
        if TREE and wires[ow][0] == 'x':   # formula shape: a mixed gate feeds exactly one later gate
            rs_ = reads[ow]
            for i_ in range(len(rs_)):
                for j_ in range(i_): cl.append([-rs_[i_], -rs_[j_]])
    # distinct, non-constant values within each kind (and pure gates differ from their inputs)
    bykind = {}
    for w in range(W):
        bykind.setdefault(wires[w][0], []).append(w)
    for k, ws in bykind.items():
        for i, w in enumerate(ws):
            vw = wires[w][1]
            if all(isinstance(z, bool) for z in vw):
                continue
            cl.append([z for z in vw]); cl.append([-z for z in vw])
            for w2 in ws[:i]:
                v2 = wires[w2][1]
                if all(isinstance(z, bool) for z in v2):
                    cl.append([-vw[s] if v2[s] else vw[s] for s in range(len(vw))])
                else:
                    es = []
                    for s in range(len(vw)):
                        e = f.new(); es.append(e)
                        cl.append([-e, vw[s], v2[s]]); cl.append([-e, -vw[s], -v2[s]])
                    cl.append(es)
    # colex order of consecutive gates of one segment that do not read each other
    for gi in range(len(gates) - 1):
        (w1, u1, v1, _o1, s1), (w2, u2, v2, _o2, s2) = gates[gi], gates[gi + 1]
        if wires[w1][0] != wires[w2][0]:
            continue
        pos2 = {w: j for j, w in enumerate(s2)}
        if w1 not in pos2:
            continue
        rd = [u2[pos2[w1]], v2[pos2[w1]]]
        idx = [pos2[w] for w in s1]   # s1 is a prefix-compatible subset of s2 in wire order
        for a in range(len(s1)):
            for b in range(a):
                cl.append([-v1[a], -v2[idx[b]]] + rd)
        for r in range(len(s1)):
            for a in range(r + 1):
                for b in range(a):
                    cl.append([-v1[r], -v2[idx[r]], -u1[a], -u2[idx[b]]] + rd)
    if max_not is not None:
        nots = [g[3][2] for g in gates if g[3][2]]
        if max_not == 0:
            cl.extend([[-z] for z in nots])
        elif max_not == 1:
            for a in range(len(nots)):
                for b in range(a): cl.append([-nots[a], -nots[b]])
        elif max_not > 1:
            raise ValueError("max_not > 1 is not encoded; use -1 for unrestricted NOTs")
    return f, wires, gates, nrow, npure


def decode(model, wires, gates, nrow, npure):
    # SAT wire order: rows(6) rowgates(p) cols(6) colgates(q) mixed(m) -> Lean: rows 0..5, cols 6..11, gates 12..
    lean = {}
    for i in range(6): lean[i] = i
    for i in range(6): lean[nrow + i] = 6 + i
    nxt = 12
    out = []
    pos = lambda z: (z in model) if z > 0 else (-z not in model)
    for (ow, u, v, (g0, g1, g2), src) in gates:
        a = src[next(j for j, z in enumerate(u) if z in model)]
        b = src[next(j for j, z in enumerate(v) if z in model)]
        if g2 and pos(g2):
            out.append(("not", lean[a], None))
        else:
            out.append(("and" if pos(g0) else "or", lean[a], lean[b]))
        lean[ow] = nxt; nxt += 1
    return out


def splits(K):
    if os.environ.get("UB6_SPLITS"):   # e.g. "4,1 3,1 5,1"
        return [tuple(map(int, z.split(","))) for z in os.environ["UB6_SPLITS"].split()]
    s = [(p, q) for p in range(0, 9) for q in range(0, 9) if K - p - q >= 3]
    # most plausible first: balanced pure work, mixed segment about half
    return sorted(s, key=lambda pq: (abs(pq[0] - pq[1]) + abs(K - pq[0] - pq[1] - K // 2), pq))


def solve(T, K, max_not, tlim, jobs=6, log=None):
    t0 = time.time()
    todo = splits(K)
    run = []   # (proc, path, meta)
    tmpd = tempfile.mkdtemp(prefix="ub6sat")
    res = None
    try:
        while (todo or run) and time.time() - t0 < tlim and res is None:
            while todo and len(run) < jobs:
                p, q = todo.pop(0)
                f, wires, gates, nrow, npure = build(T, p, q, K - p - q, max_not)
                path = os.path.join(tmpd, f"{p}_{q}.cnf")
                with open(path, "w") as fh:
                    fh.write(f"p cnf {f.n} {len(f.cl)}\n")
                    fh.write("".join(" ".join(map(str, c)) + " 0\n" for c in f.cl))
                per = os.environ.get("UB6_SPLIT_T", "30")
                pr = subprocess.Popen(["kissat", "-q", "--sat", f"--time={per}", path],
                                      stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
                run.append((pr, path, (wires, gates, nrow, npure), (p, q), time.time()))
            time.sleep(0.02)
            for item in list(run):
                pr, path, meta, pq, ts = item
                if pr.poll() is None:
                    continue
                run.remove(item)
                outp = pr.stdout.read()
                st = "SAT" if "s SATISFIABLE" in outp else "UNSAT" if "s UNSATISFIABLE" in outp else "UNKNOWN"
                if log: log(f"split p={pq[0]} q={pq[1]} {st} {time.time() - ts:.1f}s")
                if st == "SAT":
                    model = {z for ln in outp.splitlines() if ln.startswith("v ") for z in map(int, ln[2:].split()) if z > 0}
                    res = decode(model, *meta)
                    break
    finally:
        for pr, *_ in run:
            pr.kill(); pr.wait()
        for fn in os.listdir(tmpd):
            os.unlink(os.path.join(tmpd, fn))
        os.rmdir(tmpd)
    return res


# ---- fast path: rectangle sums (monotone). T = OR of a rectangles AND(row wire, column wire), the row and column
# wires built by p and q AND/OR gates over their own family. Size p + q + 2a - 1. Small CNFs, most splits UNSAT in ms.
def m1_build(T, p, q, a, nots=False, negtop=False):
    f = F(); cl = f.cl
    nvars = []
    if negtop: T = ~T & FULL

    def fam(n):
        vals = [[r == i for r in range(6)] for i in range(6)]
        sel = []
        for g in range(n):
            W = len(vals)
            u = [f.new() for _ in range(W)]; v = [f.new() for _ in range(W)]
            f.one(u); f.one(v)
            o = f.new()  # true = OR
            nt = f.new() if nots else None   # NOT of operand u (o ignored)
            if nt: nvars.append(nt)
            for j in range(W):
                for l in range(j + 1): cl.append([-u[j], -v[l]] + ([nt] if nt else []))
            xs = [f.new() for _ in range(6)]
            for s in range(6):
                A, B, X = f.new(), f.new(), xs[s]
                for j in range(W):
                    y = vals[j][s]
                    for sl, P in ((u[j], A), (v[j], B)):
                        if y is True: cl.append([-sl, P])
                        elif y is False: cl.append([-sl, -P])
                        else: cl.append([-sl, -y, P]); cl.append([-sl, y, -P])
                e = [nt] if nt else []
                cl.extend([c + e for c in ([o, -X, A], [o, -X, B], [o, -A, -B, X], [-o, -A, X], [-o, -B, X], [-o, -X, A, B])])
                if nt: cl.extend([[-nt, -X, -A], [-nt, X, A]])
            vals.append(xs); sel.append((u, v, o, nt))
        return vals, sel
    rv, rs = fam(p); cv, cs = fam(q)
    for i in range(len(nvars)):
        for j in range(i): cl.append([-nvars[i], -nvars[j]])
    rects = []
    for k in range(a):
        su = [f.new() for _ in rv]; sv = [f.new() for _ in cv]
        f.one(su); f.one(sv)
        A = [f.new() for _ in range(6)]; B = [f.new() for _ in range(6)]
        for P, sel, vals in ((A, su, rv), (B, sv, cv)):
            for s in range(6):
                for j, vv in enumerate(vals):
                    y = vv[s]
                    if y is True: cl.append([-sel[j], P[s]])
                    elif y is False: cl.append([-sel[j], -P[s]])
                    else: cl.append([-sel[j], -y, P[s]]); cl.append([-sel[j], y, -P[s]])
        rects.append((su, sv))
        for r in range(6):
            for c in range(6):
                if not (T >> (6 * r + c)) & 1: cl.append([-A[r], -B[c]])
        rects[-1] = (su, sv, A, B)
    for r in range(6):
        for c in range(6):
            if (T >> (6 * r + c)) & 1:
                zs = []
                for (su, sv, A, B) in rects:
                    z = f.new(); zs.append(z); cl.append([-z, A[r]]); cl.append([-z, B[c]])
                cl.append(zs)
    return f, rs, cs, rects


def m1_decode(model, p, q, rs, cs, rects, negtop=False):
    pos = lambda z: z in model
    out = []
    rmap = list(range(6)); cmap = list(range(6, 12))
    for fam, mp in ((rs, rmap), (cs, cmap)):
        for (u, v, o, nt) in fam:
            a = next(j for j, z in enumerate(u) if pos(z)); b = next(j for j, z in enumerate(v) if pos(z))
            out.append(("not", mp[a], None) if nt and pos(nt) else ("or" if pos(o) else "and", mp[a], mp[b]))
            mp.append(11 + len(out))
    terms = []
    for (su, sv, A, B) in rects:
        a = rmap[next(j for j, z in enumerate(su) if pos(z))]; b = cmap[next(j for j, z in enumerate(sv) if pos(z))]
        if ("and", a, b) in out:
            continue   # duplicate rectangle: the witness is smaller than the slot count
        out.append(("and", a, b)); terms.append(11 + len(out))
    acc = terms[0]
    for t in terms[1:]:
        out.append(("or", acc, t)); acc = 11 + len(out)
    if negtop:
        out.append(("not", acc, None))
    return out


def m1_solve(T, N, tlim, log=None, max_not=None):
    t0 = time.time()
    tmpd = tempfile.mkdtemp(prefix="ub6m1")
    modes = [(False, False)] if not max_not else [(True, False), (False, True)]
    try:
      for nots, negtop in modes:
        for a in range(1, N // 2 + 2):
            pq = N - 2 * a + 1 - (1 if negtop else 0)
            for p in range(0, min(pq, 10) + 1):
                q = pq - p
                if q > 10 or time.time() - t0 > tlim:
                    continue
                f, rs, cs, rects = m1_build(T, p, q, a, nots, negtop)
                path = os.path.join(tmpd, "m1.cnf")
                with open(path, "w") as fh:
                    fh.write(f"p cnf {f.n} {len(f.cl)}\n")
                    fh.write("".join(" ".join(map(str, c)) + " 0\n" for c in f.cl))
                left = max(1, int(min(float(os.environ.get("UB6_M1_SPLIT_T", "5")), tlim - (time.time() - t0))))
                r = subprocess.run(["kissat", "-q", f"--time={left}", path], capture_output=True, text=True)
                if log: log(f"m1 not={nots} negtop={negtop} a={a} p={p} q={q} {'SAT' if 's SATISFIABLE' in r.stdout else 'UNSAT' if 's UNSAT' in r.stdout else 'UNKNOWN'}")
                if "s SATISFIABLE" in r.stdout:
                    model = {z for ln in r.stdout.splitlines() if ln.startswith("v ") for z in map(int, ln[2:].split()) if z > 0}
                    return m1_decode(model, p, q, rs, cs, rects, negtop)
    finally:
        for fn in os.listdir(tmpd): os.unlink(os.path.join(tmpd, fn))
        os.rmdir(tmpd)
    return None


# ---- large-neighbourhood search: shrink a known circuit one gate at a time. Delete gate d, free every operand that
# read it, free the gates in a random window S completely, and ask SAT for the (n-1)-gate circuit. Tiny CNFs.
def lns_cnf(T, spec, max_not):
    """spec[i] = (op|None, a|None, b|None): None = free. Returns F and per-gate decoding handles."""
    f = F(); cl = f.cl
    x = []
    hs = []

    def y(w, t):
        return bool((INP[w] >> t) & 1) if w < 12 else x[w - 12][t]

    nots = []
    for i, (op, a, b) in enumerate(spec):
        W = 12 + i
        xs = [f.new() for _ in range(36)]
        if op is None:
            if max_not is None:
                g0 = f.new(); g1 = -g0; g2 = None
            else:
                g0, g1, g2 = f.new(), f.new(), f.new(); f.one([g0, g1, g2]); nots.append(g2)
        else:
            g0, g1, g2 = (op == "and"), (op == "or"), (op == "not")
            if op == "not": nots.append(True)
        sels = []
        for k, fixed in enumerate((a, b)):
            if fixed is not None and not (k == 1 and op == "not"):
                sels.append((fixed, None)); continue
            u = [f.new() for _ in range(W)]; f.one(u)
            P = [f.new() for _ in range(36)]
            for j in range(W):
                for t in range(36):
                    z = y(j, t)
                    if z is True: cl.append([-u[j], P[t]])
                    elif z is False: cl.append([-u[j], -P[t]])
                    else: cl.append([-u[j], -z, P[t]]); cl.append([-u[j], z, -P[t]])
            sels.append((None, (u, P)))
        hs.append((g0, g1, g2, sels))

        def opnd(k, t):
            fixed, h = sels[k]
            return y(fixed, t) if fixed is not None else h[1][t]
        for t in range(36):
            A, B, X = opnd(0, t), opnd(1, t), xs[t]
            for gate, cls in ((g0, ([-X, A], [-X, B], [('n', A), ('n', B), X])),
                              (g1, ([('n', A), X], [('n', B), X], [-X, A, B])),
                              (g2, ([-X, ('n', A)], [X, A]))):
                if gate is False or gate is None:
                    continue
                for c in cls:
                    out = [] if gate is True else [-gate]; sat = False
                    for z in c:
                        if isinstance(z, tuple):
                            z = (not z[1]) if isinstance(z[1], bool) else -z[1]
                        elif isinstance(z, bool):
                            pass
                        if z is True: sat = True; break
                        if z is False: continue
                        out.append(z)
                    if not sat: cl.append(out)
        x.append(xs)
    for t in range(36):
        cl.append([x[-1][t] if (T >> t) & 1 else -x[-1][t]])
    if max_not is not None:
        fixedn = sum(1 for z in nots if z is True)
        free = [z for z in nots if z is not True]
        if fixedn > max_not: return None, None
        if fixedn == max_not: cl.extend([[-z] for z in free])
        else:
            for i in range(len(free)):
                for j in range(i): cl.append([-free[i], -free[j]])
    return f, hs


def lns_decode(model, spec, hs):
    pos = lambda z: z is True or (z not in (None, False) and z in model)
    out = []
    for (op, a, b), (g0, g1, g2, sels) in zip(spec, hs):
        ops = "not" if pos(g2) else "and" if pos(g0) else "or"
        ab = []
        for fixed, h in sels:
            ab.append(fixed if fixed is not None else next(j for j, z in enumerate(h[0]) if z in model))
        out.append((ops, ab[0], None if ops == "not" else (ab[1] if len(ab) > 1 else ab[0])))
    return out


def evaluate(gates):
    v = list(INP)
    for op, a, b in gates:
        v.append(v[a] & v[b] if op == "and" else v[a] | v[b] if op == "or" else ~v[a] & FULL)
    return v


def lns(T, gates, N, max_not, tlim, w=5, per=2, seed=1, log=None):
    import random
    rng = random.Random(seed)
    t0 = time.time()
    cur = list(gates)
    tmpd = tempfile.mkdtemp(prefix="ub6lns")
    path = os.path.join(tmpd, "l.cnf")
    tries = 0
    stats = {}
    try:
        while len(cur) > N and time.time() - t0 < tlim:
            n = len(cur); tries += 1
            d = rng.randrange(n - 1) if n > 1 else 0
            S = set(rng.sample([i for i in range(n) if i != d], min(w, n - 1)))
            spec = []
            for i, (op, a, b) in enumerate(cur):
                if i == d: continue
                ren = lambda z: None if z is None or z == 12 + d else (z - 1 if z > 12 + d else z)
                if i in S:
                    spec.append((None, None, None))
                else:
                    na, nb = ren(a), (ren(b) if op != "not" else None)
                    spec.append((op, na, nb if op != "not" else 0))
                    if op != "not" and b is not None and b == 12 + d: spec[-1] = (op, na, None)
                    if a == 12 + d: spec[-1] = (op, None, spec[-1][2])
            f, hs = lns_cnf(T, spec, max_not)
            if f is None: continue
            with open(path, "w") as fh:
                fh.write(f"p cnf {f.n} {len(f.cl)}\n")
                fh.write("".join(" ".join(map(str, c)) + " 0\n" for c in f.cl))
            r = subprocess.run(["kissat", "-q", f"--time={per}", path], capture_output=True, text=True)
            st = "S" if "s SATISFIABLE" in r.stdout else "U" if "s UNSAT" in r.stdout else "?"
            stats[st] = stats.get(st, 0) + 1
            if "s SATISFIABLE" in r.stdout:
                model = {z for ln in r.stdout.splitlines() if ln.startswith("v ") for z in map(int, ln[2:].split()) if z > 0}
                new = lns_decode(model, spec, hs)
                if evaluate(new)[-1] == T:
                    cur = new
                    if log: log(f"lns -> {len(cur)} gates after {tries} tries")
    finally:
        if os.path.exists(path): os.unlink(path)
        os.rmdir(tmpd)
        if log: log(f"lns stats {stats}")
    return cur if len(cur) <= N else None
