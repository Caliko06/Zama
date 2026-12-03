#!/usr/bin/env python3
"""ub7.py TABLE [--max K] [--time S] [--workers W]
Upper bound for 7-input AND/OR/NOT circuit size via C CGP (ub7/cgp7.c), descending K in parallel.
Prints {"k":k,"gates":[["and"|"or"|"not",a,b?],...]}; wires 0..6 inputs, gate j = wire 7+j, output last."""
import sys, os, subprocess, time, json, argparse
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ub7")
BIN = os.path.join(D, "cgp7")
if not os.path.exists(BIN) or os.path.getmtime(BIN) < os.path.getmtime(BIN + ".c"):
    subprocess.check_call(["cc", "-O3", "-mcpu=native", "-o", BIN, BIN + ".c"])
NAMES = ["and", "or", "not"]

def evaluate(gates, T):
    w = [sum(1 << r for r in range(128) if (r >> i) & 1) for i in range(7)]
    M = (1 << 128) - 1
    for g in gates:
        if g[0] == "not": w.append(~w[g[1]] & M)
        elif g[0] == "and": w.append(w[g[1]] & w[g[2]])
        else: w.append(w[g[1]] | w[g[2]])
    return w[-1] == T

def parse(line):
    v = list(map(int, line.split())); n = v[0]; gs = []
    for i in range(n):
        o, a, b = v[1 + 3 * i: 4 + 3 * i]
        gs.append([NAMES[o], a] + ([b] if o != 2 else []))
    return gs

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("table", type=int)
    ap.add_argument("--max", type=int, default=15); ap.add_argument("--time", type=float, default=60)
    ap.add_argument("--workers", type=int, default=4); a = ap.parse_args()
    T = a.table; t0 = time.time(); best = None; procs = []; seed = int(T % 1000003)
    def launch(K):
        nonlocal seed; seed += 1
        rem = a.time - (time.time() - t0)
        p = subprocess.Popen(["nice", "-n", "10", BIN, str(T), str(K), str(max(rem, 0.1)), str(seed)], stdout=subprocess.PIPE, text=True)
        procs.append((K, p))
    ks = [min(a.max, 14), min(a.max, 12), min(a.max, 11), min(a.max, 10)][:a.workers]
    for K in ks: launch(K)
    esc = 5.0
    while procs and time.time() - t0 < a.time + 1:
        time.sleep(0.02)
        if best is None and time.time() - t0 > esc:   # nothing found: replace lowest K by a higher one
            esc += 5.0; lo = min(procs, key=lambda kp: kp[0]); hi = max(k for k, _ in procs)
            lo[1].kill(); procs.remove(lo); launch(hi + 2)
        for K, p in list(procs):
            if (K, p) not in procs or p.poll() is None: continue
            procs.remove((K, p)); out = p.stdout.read().strip()
            if p.returncode != 0 or not out: continue
            gs = parse(out)
            if not evaluate(gs, T): continue
            if best is None or len(gs) < len(best):
                best = gs; n = len(gs); tb = time.time() - t0
                print("# k=%d at %.2fs" % (n, tb), file=sys.stderr)
                for K2, p2 in list(procs):
                    if K2 >= n: p2.kill(); procs.remove((K2, p2))
                tgt = n - 1
                while len(procs) < a.workers and tgt >= 5: launch(tgt)
        if best is not None and not procs: break
        if best is None and not procs: break
    for K, p in procs: p.kill()
    if best is None: print(json.dumps({"k": None, "gates": None})); sys.exit(1)
    assert evaluate(best, T)
    print(json.dumps({"k": len(best), "gates": best}))
    print("# %.2fs" % (time.time() - t0), file=sys.stderr)
main()
