"""Exact Python transliteration of the computable defs of the foudres TableSearch engine
(merged V_meta_9946__k10.lean, lines 16-2008). Every function mirrors the Lean def it names."""
M256 = (1 << 256) - 1
M32 = 0xFFFFFFFF

def negD(d, w): return (w ^ M256) & d
def andD(d, a, b): return (a & b) & d
def orD(d, a, b): return (a | b) & d
def binD(d, isOr, a, b): return orD(d, a, b) if isOr else andD(d, a, b)

def isConstB(d, w): return (w & d) == 0 or (w & d) == d
def availB(d, bank, w):
    m = w & d
    return m == 0 or m == d or any((v & d) == m for v in bank)

def tb(n, i): return (n >> i) & 1 == 1

def projBit(rs, w):
    acc = 0
    for r in reversed(rs):
        acc = (acc << 1) | (1 if tb(w, r) else 0)
    return acc

# ---- score
def value6(a, b, c, d, e, f):
    x = int(b) + int(c)
    y = int(not e) + int(not f)
    if a:
        return y if d else max(x, max(y, max(x + y - 1, 0)))
    return 0 if d else x

def eval6(a, b, c, d, e, f, v):
    return value6(tb(v, a), tb(v, b), tb(v, c), tb(v, d), tb(v, e), tb(v, f))

def sumBelow(v, ws, n):
    for w in ws:
        vw = v(w)
        if not vw < n: return False
        n = n - vw
    return n != 0

def scoreCheck(dm, y, s, ws, code):
    a, b, c, d, e, f = [(code >> (8 * i)) & 255 for i in range(6)]
    if not all(tb(dm, q) for q in (a, b, c, d, e, f)): return False
    if len(ws) != s + 1: return False
    v = lambda w: eval6(a, b, c, d, e, f, w)
    return sumBelow(v, ws, v(y))

def scr(dm, y, s, pool, zs):
    return len(zs) == s + 1 and any(scoreCheck(dm, y, s, zs, c) for c in pool)

# ---- cuts
def runChoices(d, pool, p, bits):
    pool = list(pool)
    for _ in range(p):
        code = bits & 1023
        op = code & 3; ia = (code >> 2) & 15; ib = (code >> 6) & 15
        if ia < len(pool) and (op == 2 or ib < len(pool)):
            a = pool[ia]; b = pool[ib] if ib < len(pool) else 0
            w = negD(d, a) if op == 2 else binD(d, op == 1, a, b)
            pool.append(w); bits >>= 10
        else:
            return None
    return pool

def checkCutEntry(dSub, rootsSub, LSub, s, ws, hint):
    p = (hint >> 8) & 15
    if not (s + p < LSub + sum(1 for w in ws if isConstB(dSub, w))): return False
    pool = runChoices(dSub, rootsSub, p, hint >> 12)
    if pool is None: return False
    return all(availB(dSub, pool, w) for w in ws)

# ---- coverage-pruned successor enumeration (nextD_cov), yields successor decorated lists
def colB(mp, d, p):
    return ((p[0] ^ mp) & p[1]) if d else (p[0] ^ p[1])
def addC(x, c):
    return (c[0] | x, c[1] | (c[0] & x), c[2] | (c[1] & x))
def cov3(mp, d, dws):
    c = (0, 0, 0)
    for dw in dws:
        c = addC(colB(mp, d, (dw[1], dw[2])), c)
    return c
def takeOne(c, x): return (c[0] ^ x) | c[1]
def takeTwo(c, x, y): return (c[0] ^ (x | y)) | (c[1] & (x ^ y)) | c[2]

def erase(xs, x):
    xs = list(xs)
    for i, v in enumerate(xs):
        if v == x:
            del xs[i]; break
    return xs

def nextD_cov(dm, mp, s, slack, dws):
    """all successor lists f is applied to (in Lean evaluation order), as lists of (w,p1,p2)"""
    out = []
    ln = len(dws)
    covF = cov3(mp, False, dws); covT = cov3(mp, True, dws)
    du0 = ln == s + 1; du1 = ln + 1 == s + 1
    db0 = max(ln - 1, 0) == s + 1; db1 = ln == s + 1; db2 = ln + 1 == s + 1
    present = set(x[0] for x in dws)
    for da in dws:
        a = da[0]
        if slack >= 1:
            pneg = (da[1] ^ mp, da[2] ^ mp)
            uok0 = (takeOne(covT if du0 else covF, colB(mp, du0, (da[1], da[2]))) | colB(mp, du0, pneg)) == mp
            uok1 = slack >= 2 and (((covT[0] if du1 else covF[0]) | colB(mp, du1, pneg)) == mp)
            if uok0 or uok1:
                w = negD(dm, a)
                if w != 0 and w != dm and w not in present:
                    dw = (w, pneg[0], pneg[1]); ra = erase(dws, da)
                    if uok0: out.append([dw] + ra)
                    if uok1: out.append([dw, da] + ra)
        rest = erase(dws, da)
        for db in rest:
            b = db[0]
            if not a <= b: continue
            for conj in (False, True):
                pz = (da[1] & db[1], da[2] & db[2]) if conj else (da[1] | db[1], da[2] | db[2])
                ok0 = (takeTwo(covT if db0 else covF, colB(mp, db0, (da[1], da[2])), colB(mp, db0, (db[1], db[2]))) | colB(mp, db0, pz)) == mp
                ok1a = slack >= 1 and ((takeOne(covT if db1 else covF, colB(mp, db1, (db[1], db[2]))) | colB(mp, db1, pz)) == mp)
                ok1b = slack >= 1 and ((takeOne(covT if db1 else covF, colB(mp, db1, (da[1], da[2]))) | colB(mp, db1, pz)) == mp)
                ok2 = slack >= 2 and (((covT[0] if db2 else covF[0]) | colB(mp, db2, pz)) == mp)
                if not (ok0 or ok1a or ok1b or ok2): continue
                w = andD(dm, a, b) if conj else orD(dm, a, b)
                if w == 0 or w == dm or w in present: continue
                dw = (w, pz[0], pz[1]); r = erase(rest, db)
                if ok0: out.append([dw] + r)
                if ok1a: out.append([dw, da] + r)
                if ok1b: out.append([dw, db] + r)
                if ok2: out.append([dw, da, db] + r)
    return out

# ---- hashing
def hw256(seed, w):
    C = (2654435761, 2246822519, 3266489917, 668265263, 374761393, 1274126177, 2869860233, 1640531527)
    x = sum((((w >> (32 * i)) & M32) ^ seed) * C[i] for i in range(8)) & M32
    y = ((x ^ (x >> 16)) * 2246822519) & M32
    return ((y ^ (y >> 13)) * 3266489917) & M32

_hwc = {}
def hk(seed, zs):
    t = 0
    for w in zs:
        k = (seed, w)
        h = _hwc.get(k)
        if h is None:
            h = _hwc[k] = hw256(seed, w)
        t += h
    return t & M32

# ---- symmetries
def moveBits(tag, d, w):
    return ((w & tag) << d) | ((w >> d) & tag) | (w ^ ((w & tag) | (w & (tag << d))))
def applyMoves(ms, w):
    for t, d in ms: w = moveBits(t, d, w)
    return w
def moveOK256(p):
    return (p[0] & (p[0] << p[1])) == 0 and moveBits(p[0], p[1], M256) == M256

def pickMin(seed, orig, syms):
    best = orig; bestH = hk(seed, orig)
    for ms in syms:
        img = [applyMoves(ms, w) for w in orig]
        h = hk(seed, img)
        if h < bestH: best, bestH = img, h
    return best

def fld(T, w, i):
    m = M32 if w == 32 else (1 << 52) - 1 if w == 52 else M256 if w == 256 else (1 << w) - 1
    return (T >> (w * i)) & m

def bsr(read, h, f, lo, hi):
    for _ in range(f):
        if lo + 1 < hi:
            mid = (lo + hi) // 2
            if read(mid) <= h: lo = mid
            else: hi = mid
        else:
            return lo
    return lo

XS256 = [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
         0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
         0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
         0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
         0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
         0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
         0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
         0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def dom_of(X):
    """points p < 64 whose variables outside X are 0"""
    d = 0
    for p in range(64):
        if p & ~X & 63 == 0: d |= 1 << p
    return d

def pairs_of(dm, T):
    pts = [p for p in range(64) if tb(dm, p)]
    out = []
    for u in pts:
        if tb(T, u): continue
        for i in range(6):
            v = u | (1 << i)
            if v != u and tb(dm, v) and tb(T, v): out.append((u, v))
    return out
