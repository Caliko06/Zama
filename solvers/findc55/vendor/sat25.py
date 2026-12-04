#!/usr/bin/env python3
"""Pure-segment normal form 25-bit Kissat circuit finder for 5x5 onerow tables (AND/OR/NOT, fan-in<=2).

Any 5x5 one-active-row, one-active-column circuit reorders into:
  [row segment: p gates] [column segment: q gates] [mixed segment: m gates]
where mixed binary gates never read two wires from the same pure family, and mixed NOT gates read mixed wires.
Runs all (p, q) splits in a parallel Kissat portfolio to find exact k=11..14 witnesses in seconds.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

INP = [0] * 10
for r in range(5):
    for c in range(5):
        p = 5 * r + c
        INP[r] |= (1 << p)
        INP[5 + c] |= (1 << p)
M25 = (1 << 25) - 1


def eval_circuit(gates, out_idx):
    v = list(INP)
    for op, a, b in gates:
        if op == 0:
            v.append(v[a] & v[b])
        elif op == 1:
            v.append(v[a] | v[b])
        else:
            v.append((~v[a]) & M25)
    return v[out_idx]


class F:
    def __init__(self):
        self.n = 0
        self.cl = []

    def new(self):
        self.n += 1
        return self.n

    def one(self, v):
        self.cl.append(list(v))
        for p in range(len(v)):
            for q in range(p + 1, len(v)):
                self.cl.append([-v[p], -v[q]])


def build_split(T: int, p: int, q: int, m: int):
    f = F()
    cl = f.cl
    wires = []
    for i in range(5):
        wires.append(('r', [r == i for r in range(5)]))
    gates = []

    def val(w, t):
        k, vals = wires[w]
        return vals[t // 5] if k == 'r' else vals[t % 5] if k == 'c' else vals[t]

    def npts(k):
        return 5 if k in 'rc' else 25

    def ptmap(k, s):
        return 5 * s if k == 'r' else s

    def add_gate(kind, src, forbid_pairs):
        u = [f.new() for _ in src]
        v = [f.new() for _ in src]
        f.one(u)
        f.one(v)
        g0, g1, g2 = f.new(), f.new(), f.new()
        f.one([g0, g1, g2])
        for j in range(len(src)):
            for l in range(j + 1):
                cl.append([-u[j], -v[l], g2])
            cl.append([-g2, -u[j], v[j]])
        for j, l in forbid_pairs:
            cl.append([-u[j], -v[l], g2])
            cl.append([-u[l], -v[j], g2])
        n = npts(kind)
        xs = [f.new() for _ in range(n)]
        for s in range(n):
            t = ptmap(kind, s)
            A, B, X = f.new(), f.new(), xs[s]
            for j, w in enumerate(src):
                y = val(w, t)
                for sel, P in ((u[j], A), (v[j], B)):
                    if y is True:
                        cl.append([-sel, P])
                    elif y is False:
                        cl.append([-sel, -P])
                    else:
                        cl.append([-sel, -y, P])
                        cl.append([-sel, y, -P])
            cl.extend([
                [-g0, -X, A], [-g0, -X, B], [-g0, -A, -B, X],
                [-g1, -A, X], [-g1, -B, X], [-g1, -X, A, B],
                [-g2, -X, -A], [-g2, X, A],
            ])
        if kind == 'x':
            fb = set(forbid_pairs)
            for l in range(len(src)):
                for j in range(l):
                    if (l, j) in fb or (j, l) in fb:
                        continue
                    sv = f.new()
                    cl.extend([[-sv, u[j]], [-sv, v[l]], [sv, -u[j], -v[l]]])
                    for s_pt in range(n):
                        yj, yl, X_ = val(src[j], s_pt), val(src[l], s_pt), xs[s_pt]
                        for c_pat in ([-g0, -X_, yj], [-g0, -X_, yl], [-g0, ('n', yj), ('n', yl), X_],
                                      [-g1, ('n', yj), X_], [-g1, ('n', yl), X_], [-g1, -X_, yj, yl]):
                            out_c = [-sv]
                            sat_c = False
                            for z in c_pat:
                                if isinstance(z, tuple):
                                    z = (not z[1]) if isinstance(z[1], bool) else -z[1]
                                if z is True:
                                    sat_c = True
                                    break
                                if z is False:
                                    continue
                                out_c.append(z)
                            if not sat_c:
                                cl.append(out_c)
        wires.append((kind, xs))
        gates.append((len(wires) - 1, u, v, (g0, g1, g2), list(src)))

    for _ in range(p):
        add_gate('r', list(range(len(wires))), [])
    nrow = len(wires)
    for i in range(5):
        wires.append(('c', [c == i for c in range(5)]))
    for _ in range(q):
        add_gate('c', list(range(nrow, len(wires))), [])
    npure = len(wires)
    for _ in range(m):
        src = list(range(len(wires)))
        fam = lambda w: 'r' if w < nrow else ('c' if w < npure else 'x')
        forbid = [(a, b) for a in range(len(src)) for b in range(a) if fam(a) == fam(b) != 'x']
        add_gate('x', src, forbid)
        g2 = gates[-1][3][2]
        u = gates[-1][1]
        for j in range(npure):
            cl.append([-g2, -u[j]])

    out = wires[-1][1]
    for t in range(25):
        cl.append([out[t] if (T >> t) & 1 else -out[t]])

    reads = {g[0]: [] for g in gates}
    for ow, u, v, _ops, src in gates:
        for j, w in enumerate(src):
            if w in reads:
                reads[w] += [u[j], v[j]]
    for ow, *_ in gates[:-1]:
        cl.append(reads[ow])

    bykind = {}
    for w in range(len(wires)):
        bykind.setdefault(wires[w][0], []).append(w)
    for _k_kind, ws in bykind.items():
        for i, w in enumerate(ws):
            vw = wires[w][1]
            if all(isinstance(z, bool) for z in vw):
                continue
            cl.append([z for z in vw])
            cl.append([-z for z in vw])
            for w2 in ws[:i]:
                v2 = wires[w2][1]
                if all(isinstance(z, bool) for z in v2):
                    cl.append([-vw[s] if v2[s] else vw[s] for s in range(len(vw))])
                else:
                    es = []
                    for s in range(len(vw)):
                        e = f.new()
                        es.append(e)
                        cl.append([-e, vw[s], v2[s]])
                        cl.append([-e, -vw[s], -v2[s]])
                    cl.append(es)

    for gi in range(len(gates) - 1):
        (w1, u1, v1, _o1, s1), (w2, u2, v2, _o2, s2) = gates[gi], gates[gi + 1]
        if wires[w1][0] != wires[w2][0]:
            continue
        pos2 = {w: j for j, w in enumerate(s2)}
        if w1 not in pos2:
            continue
        rd = [u2[pos2[w1]], v2[pos2[w1]]]
        idx = [pos2[w] for w in s1]
        for a in range(len(s1)):
            for b in range(a):
                cl.append([-v1[a], -v2[idx[b]]] + rd)
        for r in range(len(s1)):
            for a in range(r + 1):
                for b in range(a):
                    cl.append([-v1[r], -v2[idx[r]], -u1[a], -u2[idx[b]]] + rd)

    return f, wires, gates, nrow, npure


def decode(model, wires, gates, nrow, npure):
    lean = {}
    for i in range(5):
        lean[i] = i
    for i in range(5):
        lean[nrow + i] = 5 + i
    nxt = 10
    out = []
    pos = lambda z: (z in model) if z > 0 else (-z not in model)
    for ow, u, v, (g0, g1, g2), src in gates:
        a = src[next(j for j, z in enumerate(u) if z in model)]
        b = src[next(j for j, z in enumerate(v) if z in model)]
        if pos(g2):
            out.append((2, lean[a], 0))
        else:
            out.append((0 if pos(g0) else 1, lean[a], lean[b]))
        lean[ow] = nxt
        nxt += 1
    return out


def splits_for_k(K: int):
    s = [(p, q) for p in range(0, 6) for q in range(0, 6) if K - p - q >= 2]
    return sorted(s, key=lambda pq: (pq[0] + pq[1], abs(pq[0] - pq[1]), pq))


def solve_k_portfolio(T: int, K: int, per_split_t: float = 2.5, jobs: int = 8, sat_mode: bool = True):
    t0 = time.monotonic()
    todo = splits_for_k(K)
    run = []
    tmpd = tempfile.mkdtemp(prefix="s25p_")
    unsat_cnt = 0
    total_splits = len(todo)
    res = None
    try:
        while (todo or run) and res is None:
            while todo and len(run) < jobs:
                p, q = todo.pop(0)
                f, wires, gates, nrow, npure = build_split(T, p, q, K - p - q)
                path = os.path.join(tmpd, f"{p}_{q}.cnf")
                with open(path, "w") as fh:
                    fh.write(f"p cnf {f.n} {len(f.cl)}\n")
                    fh.write("".join(" ".join(map(str, c)) + " 0\n" for c in f.cl))
                kissat_bin = shutil.which("kissat") or "kissat"
                cmd = [kissat_bin, "-q"] + (["--sat"] if sat_mode else []) + [f"--time={int(max(1, round(per_split_t)))}", path]
                pr = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
                run.append((pr, path, (wires, gates, nrow, npure), (p, q), time.monotonic()))
            time.sleep(0.02)
            for item in list(run):
                pr, path, meta, pq, ts = item
                if pr.poll() is None:
                    continue
                run.remove(item)
                outp = pr.stdout.read()
                if "s SATISFIABLE" in outp:
                    model = {z for ln in outp.splitlines() if ln.startswith("v ") for z in map(int, ln[2:].split()) if z > 0}
                    gs = decode(model, *meta)
                    out_idx = 10 + K - 1
                    assert eval_circuit(gs, out_idx) == T
                    res = ("SAT", gs, out_idx, pq, round(time.monotonic() - t0, 2))
                    break
                elif "s UNSATISFIABLE" in outp:
                    unsat_cnt += 1
        if res is not None:
            return res
        if unsat_cnt == total_splits:
            return ("UNSAT", None, None, None, round(time.monotonic() - t0, 2))
        return ("INDET", None, None, (unsat_cnt, total_splits), round(time.monotonic() - t0, 2))
    finally:
        for pr, *_ in run:
            pr.kill()
            pr.wait()
        for fn in os.listdir(tmpd):
            os.unlink(os.path.join(tmpd, fn))
        os.rmdir(tmpd)


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1].isdigit():
        T = int(sys.argv[1])
        K = int(sys.argv[2])
        pt = float(sys.argv[3]) if len(sys.argv) >= 4 else 2.5
        print(json.dumps(solve_k_portfolio(T, K, per_split_t=pt)))
        sys.exit(0)
