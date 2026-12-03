"""Exact circuit synthesis with kissat. synth(points, target, K, general) -> list of gates or None (UNSAT) or 'UNK'.
points: list of 6-bit ints; target: list of 0/1. Wires: 0..5 inputs, (general: 6=const0, 7=const1), then gates."""
import subprocess, tempfile, os, itertools
def synth(points, target, K, general, timeout=300):
    nin = 8 if general else 6
    nv = [0]; cl = []
    def new(): nv[0] += 1; return nv[0]
    X = [[new() for _ in points] for _ in range(K)]
    def val(w, t):
        if w < 6: return bool(points[t] >> w & 1)
        if w < nin: return w == 7
        return X[w - nin][t]
    SEL = []; uses = {}
    for j in range(K):
        W = nin + j; sels = []
        cand = [('and', a, b) for a in range(W) for b in range(a + 1, W)] + [('or', a, b) for a in range(W) for b in range(a + 1, W)]
        if general: cand += [('not', a, a) for a in range(W)]
        for (o, a, b) in cand:
            s = new(); sels.append((s, o, a, b))
            for w in {a, b}:
                if w >= nin: uses.setdefault(w - nin, []).append(s)
            for t in range(len(points)):
                x = X[j][t]; va, vb = val(a, t), val(b, t)
                if o == 'not':
                    if isinstance(va, bool): cl.append([-s, x if not va else -x])
                    else: cl += [[-s, x, va], [-s, -x, -va]]
                    continue
                # generic: x <-> f(va,vb); expand over cases
                lits = []
                for A in (0, 1):
                    for B in (0, 1):
                        r = (A and B) if o == 'and' else (A or B)
                        c = [-s]; ok = True
                        for v, bit in ((va, A), (vb, B)):
                            if isinstance(v, bool):
                                if v != bool(bit): ok = False
                            else: c.append(-v if bit else v)
                        if not ok: continue
                        c.append(x if r else -x); cl.append(c)
        cl.append([s for s, *_ in sels]); SEL.append(sels)
    for j in range(K - 1): cl.append(uses.get(j, []) or [])
    for t, b in enumerate(target): cl.append([X[K - 1][t] if b else -X[K - 1][t]])
    if any(len(c) == 0 for c in cl): return None
    fd, path = tempfile.mkstemp(suffix='.cnf'); 
    with os.fdopen(fd, 'w') as f:
        f.write('p cnf %d %d\n' % (nv[0], len(cl)))
        f.write(''.join(' '.join(map(str, c)) + ' 0\n' for c in cl))
    try:
        r = subprocess.run(['kissat', '-q', '--time=%d' % timeout, path], capture_output=True, text=True)
    finally: os.unlink(path)
    if r.returncode == 20: return None
    if r.returncode != 10: return 'UNK'
    tv = set()
    for line in r.stdout.split('\n'):
        if line.startswith('v'): tv.update(int(z) for z in line[1:].split() if int(z) > 0)
    gates = []
    for j in range(K):
        s, o, a, b = next(e for e in SEL[j] if e[0] in tv)
        gates.append((o, a, b))
    return gates
def evalc(gates, x, nin):
    w = [x >> i & 1 for i in range(6)] + ([0, 1] if nin == 8 else [])
    for o, a, b in gates:
        w.append(w[a] & w[b] if o == 'and' else w[a] | w[b] if o == 'or' else 1 - w[a])
    return w[-1]
