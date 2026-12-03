#!/usr/bin/env python3
"""Minimum monotone fan-in-2 AND/OR circuit for f_G = OR_{uv in E} x_u x_v on 8 inputs.
usage: witness.py "0-2,1-3,..." [--max 16] [--min 12] [--timeout S]
Prints {"size","o","cc"}; wires 0..7 inputs, gate k = wire 8+k, o = 8+size-1.
SAT (kissat), one process per size in parallel. Rows: edges (minimal true points) and maximal
independent sets (maximal false points) are enough for a monotone circuit; the result is then
verified on all 256 inputs. Symmetry breaking: distinct sorted operands, topological order,
every non-output gate used, consecutive independent gates lex-ordered."""
import argparse, itertools, json, os, subprocess, sys, tempfile, time

KISSAT = os.environ.get("KISSAT", "/opt/homebrew/bin/kissat")
NIN = 8

def parse(s):
    return sorted({tuple(sorted(map(int, e.split("-")))) for e in s.split(",") if e.strip()})

def rows_of(edges):
    rows = []
    for u, v in edges:
        rows.append(((1 << u) | (1 << v), 1))
    adj = lambda S: any((S >> u) & 1 and (S >> v) & 1 for u, v in edges)
    ind = [S for S in range(1 << NIN) if not adj(S)]
    for S in ind:
        if not any(T != S and T & S == S for T in ind):
            rows.append((S, 0))
    return rows

def encode(edges, n, types=None):
    rows = rows_of(edges); R = len(rows)
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cl = []
    val = [[new() for _ in range(R)] for _ in range(NIN + n)]
    for w in range(NIN):
        for r, (S, _) in enumerate(rows):
            cl.append([val[w][r] if (S >> w) & 1 else -val[w][r]])
    pa = [[new() if i < NIN + k else None for i in range(NIN + n)] for k in range(n)]
    pb = [[new() if i < NIN + k else None for i in range(NIN + n)] for k in range(n)]
    t = [new() for _ in range(n)]
    for k in range(n):
        w = NIN + k; idx = range(w)
        cl.append([pa[k][i] for i in idx]); cl.append([pb[k][i] for i in idx])
        for i, j in itertools.combinations(idx, 2):
            cl.append([-pa[k][i], -pa[k][j]]); cl.append([-pb[k][i], -pb[k][j]])
        for i in idx:
            for j in idx:
                if j <= i: cl.append([-pa[k][i], -pb[k][j]])   # a < b
        for r in range(R):
            A, B, O = new(), new(), val[w][r]
            for P, X in ((pa, A), (pb, B)):
                for i in idx:
                    cl.append([-P[k][i], -val[i][r], X]); cl.append([-P[k][i], val[i][r], -X])
            cl += [[-t[k], -A, -B, O], [-t[k], A, -O], [-t[k], B, -O],
                   [t[k], A, B, -O], [t[k], -A, O], [t[k], -B, O]]
    for u in sorted({x for e in edges for x in e}):
        cl.append([pa[k][u] for k in range(n)] + [pb[k][u] for k in range(n)])
    if types:
        for k in range(n):
            cl.append([t[k] if types[k] == "and" else -t[k]])
    for r, (_, y) in enumerate(rows):
        cl.append([val[NIN + n - 1][r] if y else -val[NIN + n - 1][r]])
    for w in range(NIN, NIN + n - 1):   # every non-output gate used
        cl.append([pa[k][w] for k in range(w - NIN + 1, n)] + [pb[k][w] for k in range(w - NIN + 1, n)])
    # consecutive gates: if k+1 does not use wire of k, (a,b,t) of k <= that of k+1 in lex (a then b)
    for k in range(n - 1):
        w = NIN + k
        if types and types[k] != types[k + 1]: continue
        for i in range(w):
            for j in range(i + 1, w):
                # gate k = (i,j) forbids gate k+1 = (i',j') lex smaller, when k+1 independent of w
                for i2 in range(w):
                    for j2 in range(i2 + 1, w):
                        if (i2, j2) < (i, j):
                            cl.append([-pa[k][i], -pb[k][j], -pa[k + 1][i2], -pb[k + 1][j2]])
    return nv[0], cl, pa, pb, t

def solve(edges, n, timeout, seed=0, types=None):
    nvars, cl, pa, pb, t = encode(edges, n, types)
    fd, path = tempfile.mkstemp(suffix=".cnf"); os.close(fd)
    with open(path, "w") as f:
        f.write(f"p cnf {nvars} {len(cl)}\n")
        for c in cl: f.write(" ".join(map(str, c)) + " 0\n")
    p = subprocess.Popen([KISSAT, "-q", f"--seed={seed}", f"--time={int(timeout)}", path],
                         stdout=subprocess.PIPE, text=True)
    return p, path, (pa, pb, t, n)

def decode(out, meta):
    pa, pb, t, n = meta
    pos = set()
    for line in out.splitlines():
        if line.startswith("v"):
            pos |= {int(x) for x in line.split()[1:] if int(x) > 0}
    gates = []
    for k in range(n):
        a = next(i for i in range(NIN + k) if pa[k][i] in pos)
        b = next(i for i in range(NIN + k) if pb[k][i] in pos)
        gates.append(("and" if t[k] in pos else "or", a, b))
    return gates

def check(edges, gates):
    for x in range(1 << NIN):
        w = [(x >> i) & 1 for i in range(NIN)]
        for op, a, b in gates:
            w.append((w[a] & w[b]) if op == "and" else (w[a] | w[b]))
        if w[-1] != int(any((x >> u) & 1 and (x >> v) & 1 for u, v in edges)):
            return False
    return True

def lean(gates):
    return "[" + ", ".join(f"⟨.{op}, [{a}, {b}]⟩" for op, a, b in gates) + "]"

def splits(n):
    """layer shapes: s OR-of-inputs gates, p AND gates, p-1 OR gates (sum of products)."""
    for p in range(2, (n + 1) // 2 + 1):
        s_ = n - (2 * p - 1)
        if s_ >= 0:
            yield ["or"] * s_ + ["and"] * p + ["or"] * (p - 1)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("edges"); ap.add_argument("--max", type=int, default=16)
    ap.add_argument("--min", type=int, default=12)
    ap.add_argument("--size", type=int, help="search only this size (e.g. the known M)")
    ap.add_argument("--jobs", type=int, default=10)
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--free", action="store_true", help="no layer restriction (slow)")
    ap.add_argument("--desc", action="store_true", help="largest size first (M=15 in 182 of 204 merged files)")
    ap.add_argument("--grace", type=float, default=0, help="after the first circuit, seconds left for smaller sizes")
    a = ap.parse_args()
    edges = parse(a.edges)
    lo, hi = (a.size, a.size) if a.size else (a.min, a.max)
    tasks = []
    for n in range(lo, hi + 1):
        for ty in ([None] if a.free else splits(n)):
            tasks.append((n, ty))
    if a.desc:
        tasks.sort(key=lambda x: -x[0])
    # a lower size is worth more: run small sizes first
    t0 = time.time(); running = []; done = {}; found = {}; t_found = [0.0]
    pending = list(tasks)
    def best_closed():
        m = min(found) if found else None
        return m is not None and all(done.get(i) in ("unsat", "unknown", "sat") for i, (n, _) in enumerate(tasks) if n < m)
    try:
        while True:
            if found and a.grace and time.time() - t_found[0] > a.grace:
                break
            if found:
                pending = [x for x in pending if x[0] < min(found)]
            while pending and len(running) < a.jobs:
                n, ty = pending.pop(0)
                rem = a.timeout - (time.time() - t0)
                if rem < 1: pending.clear(); break
                p, path, meta = solve(edges, n, rem, 0, ty)
                running.append((tasks.index((n, ty)), n, p, path, meta))
            if not running: break
            time.sleep(0.05)
            for r in list(running):
                i, n, p, path, meta = r
                if found and n >= min(found) and p.poll() is None:
                    p.kill(); p.wait(); os.unlink(path); running.remove(r); done[i] = "killed"; continue
                if p.poll() is None: continue
                out = p.stdout.read(); os.unlink(path); running.remove(r)
                if p.returncode == 10:
                    g = decode(out, meta)
                    if check(edges, g):
                        found.setdefault(n, g); done[i] = "sat"
                        t_found[0] = t_found[0] or time.time()
                    else: done[i] = "bad"
                else:
                    done[i] = "unsat" if p.returncode == 20 else "unknown"
    finally:
        for i, n, p, path, meta in running:
            if p.poll() is None: p.kill()
            try: os.unlink(path)
            except OSError: pass
    if not found:
        print(json.dumps({"error": "no circuit"})); sys.exit(1)
    n = min(found); gates = found[n]
    assert check(edges, gates), "verification failed"
    clean = all(done.get(i) == "unsat" for i, (m, _) in enumerate(tasks) if m < n)
    print(json.dumps({"size": n, "o": NIN + n - 1, "cc": lean(gates), "smaller_sizes_refuted_in_family": clean,
                      "secs": round(time.time() - t0, 1)}, ensure_ascii=False))

main()
