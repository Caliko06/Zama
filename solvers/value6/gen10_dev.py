import random
import re
#!/usr/bin/env python3
"""gen10.py N T K --gates JSON [--out DIR]

Producer of foudres-format (merged V_meta_9946__k10) exact-size certificates for a 6-input table T:
  upper: the given K-gate circuit; lower: kernel-checked state search (engine text copied verbatim from the
  merged file, ref/V_meta_9946__k10.lean lines 1-2055) over slices dom_X, with cuts against smaller slices,
  lower_iso (variable permutations) and lower_slice (essential variables).
Only per-instance data is computed here (eng.py mirrors the Lean defs)."""
import sys, os, json, time, argparse, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from eng import *

REF = os.path.join(HERE, "ref", "V_meta_9946__k10.lean")
T0 = time.time()
def log(*a): print("[gen10 %6.1fs]" % (time.time() - T0), *a, file=sys.stderr, flush=True)

class Fail(Exception): pass

def popc(x): return bin(x).count("1")

# ------------------------------------------------------------------ slices
PHYS = [0, 1, 2, 3, 5, 6]   # logical var i lives in physical var PHYS[i]; x4 = x7 = 0 on every domain:
                             # points sit at bits 0..15 of chunks 0..3; signed sums of c0..c3 have 2-adic valuation <= 5,
                             # so no wire difference < 2^16 per chunk can cancel in hk (c0+c1 = 0 mod 8 broke vars 0..5)
ZM = 0x90
def set_phys(ph):
    global PHYS, ZM
    PHYS = list(ph); ZM = sum(1 << v for v in range(8) if v not in PHYS)
# embeddings tried in order when a table hash collides (chunk vars 5,6 kept; other choices permute points)
PHYS_CAND = [[0, 1, 2, 3, 5, 6], [3, 2, 1, 0, 5, 6], [0, 1, 2, 4, 5, 6], [1, 0, 3, 4, 6, 5], [0, 2, 3, 4, 5, 6],
             [4, 3, 2, 1, 6, 5], [1, 2, 3, 4, 5, 6], [2, 0, 1, 3, 6, 5], [0, 1, 3, 4, 5, 6], [3, 1, 0, 2, 5, 6]]
def lg(p): return sum(((p >> PHYS[j]) & 1) << j for j in range(6))
class Slice:
    def __init__(self, T, X):
        self.X = X; self.vars = [i for i in range(6) if X >> i & 1]
        self.dm = sum(1 << p for p in range(256) if p & ZM == 0 and lg(p) & ~X == 0)
        self.goal = sum(1 << p for p in range(256) if T >> (lg(p) & X) & 1)
        self.Y = self.goal & self.dm
        self.roots = [XS256[PHYS[i]] for i in self.vars]
        self.xs = [r & self.dm for r in self.roots]
        self.pairs = []
        for u in range(256):
            if not tb(self.dm, u) or tb(self.goal, u): continue
            for i in range(6):
                v = u ^ (1 << PHYS[i])
                if v != u and tb(self.dm, v) and tb(self.goal, v): self.pairs.append((u, v))
        self.r1 = [p[0] for p in self.pairs]; self.r2 = [p[1] for p in self.pairs]
        self.mp = (1 << len(self.pairs)) - 1
        self.L = None; self.how = None
        self._cheap = None
    def const(self): return isConstB(self.dm, self.goal)
    def essential(self, i):
        b = 1 << PHYS[i]
        return any(tb(self.dm, u) and not u & b and tb(self.goal, u) != tb(self.goal, u | b) for u in range(256))
    def ftab(self):
        """restricted function as a tuple over the 2^|X| assignments of its vars (in var order)"""
        n = len(self.vars); out = []
        for a in range(1 << n):
            p = sum(1 << PHYS[self.vars[j]] for j in range(n) if a >> j & 1)
            out.append(tb(self.goal, p))
        return tuple(out)
    def cheap(self):
        """masked wire value -> shortest program (list of 10-bit codes) of <= 3 gates from roots (runChoices)"""
        if self._cheap is not None: return self._cheap
        d = self.dm; base = [r & d for r in self.roots]; tab = {}
        def rec(pool, prog, depth):
            n = len(pool)
            cand = []
            for ia in range(n):
                cand.append((2 | ia << 2, negD(d, pool[ia])))
                for ib in range(ia + 1, n):
                    cand.append((0 | ia << 2 | ib << 6, andD(d, pool[ia], pool[ib])))
                    cand.append((1 | ia << 2 | ib << 6, orD(d, pool[ia], pool[ib])))
            for code, w in cand:
                if w == 0 or w == d or w in pool: continue
                p2 = prog + [code]
                if w not in tab or len(tab[w]) > len(p2): tab[w] = p2
                if depth > 1: rec(pool + [w], p2, depth - 1)
        rec(base, [], 3)
        self._cheap = tab
        return tab

def hint_of(idx, prog):
    bits = 0
    for j, c in enumerate(prog): bits |= c << (10 * j)
    return idx | len(prog) << 8 | bits << 12

def concat_prog(nroots, progs):
    out = []
    for pr in progs:
        off = len(out)
        for c in pr:
            op = c & 3; ia = (c >> 2) & 15; ib = (c >> 6) & 15
            if ia >= nroots: ia += off
            if op != 2 and ib >= nroots: ib += off
            if op == 2: ib = 0
            out.append(op | ia << 2 | ib << 6)
    return out

# ------------------------------------------------------------------ search
class Search:
    def __init__(self, sl, subs, syms, seed=0, pool=()):
        self.sl = sl; self.subs = subs      # subs: list of proven Slice (proper sub-slices), cut candidates
        self.pool = list(pool)
        self.seed = seed; self.alive = {}
        self.syms = syms
        self.memo = {}; self.tab = {}; self.tabH = {}; self.cuts = {}; self.free = set()
        self.deco_c = {}
        self.nsucc = 0
    def deco(self, w):
        r = self.deco_c.get(w)
        if r is None: r = self.deco_c[w] = (w, projBit(self.sl.r1, w), projBit(self.sl.r2, w))
        return r
    def find_cut(self, s, cz):
        for j, sub in enumerate(self.subs[:8]):
            d = sub.dm
            nconst = sum(1 for w in cz if isConstB(d, w))
            room = sub.L + nconst - s - 1          # need p <= room
            if room < 0: continue
            base = [r & d for r in sub.roots]
            targets = []
            for w in cz:
                m = w & d
                if m == 0 or m == d or m in base or m in targets: continue
                targets.append(m)
            if not targets:
                h = hint_of(j, [])
            else:
                if len(targets) > min(room, 4): continue
                ch = sub.cheap(); progs = []; have = set(); tot = 0; ok = True
                for t in targets:
                    if t in have: continue
                    pr = ch.get(t)
                    if pr is None: ok = False; break
                    progs.append(pr); tot += len(pr)
                    if tot > min(room, 4): ok = False; break
                if not ok: continue
                h = hint_of(j, concat_prog(len(sub.roots), progs))
            assert checkCutEntry(d, sub.roots, sub.L, s, cz, h), "cut self-check"
            return h
        return None
    def succ_ok(self, s, zs):
        if self.pool and scr(self.sl.dm, self.sl.Y, s, self.pool, zs): return True
        cz = pickMin(self.seed, zs, self.syms); h = hk(self.seed, cz); key = tuple(sorted(cz))
        c = self.cuts.setdefault(s, {})
        if h in c:
            sub = self.subs[c[h] & 255]
            if checkCutEntry(sub.dm, sub.roots, sub.L, s, cz, c[h]): return True
        elif self.subs:
            hint = self.find_cut(s, cz)
            if hint is not None:
                c[h] = hint; return True
        if key in self.tab.setdefault(s, {}): return True
        if not self.dead(s, key): return False
        th = self.tabH.setdefault(s, {})
        if h in th and th[h] != key: raise Fail("hash collision in table level %d slice %d: %s vs %s" % (s, self.sl.X, [hex(w) for w in key], [hex(w) for w in th[h]]))
        th[h] = key; self.tab[s][key] = h
        return True
    def dead(self, s, key):
        m = self.memo.get((s, key))
        if m is not None: return m
        sl = self.sl
        if s == 0:
            r = list(key) != [sl.Y]
        else:
            dws = [self.deco(w) for w in key]
            slack = max(s + 1 - len(dws), 0)
            r = True
            succ = nextD_cov(sl.dm, sl.mp, s - 1, slack, dws); self.nsucc += len(succ)
            for sc in succ:
                if not self.succ_ok(s - 1, [x[0] for x in sc]):
                    r = False; self.alive[(s, key)] = tuple(sorted(pickMin(self.seed, [x[0] for x in sc], self.syms))); break
        self.memo[(s, key)] = r
        return r
    def root_ok(self, s):
        return self.succ_ok(s, list(self.sl.xs))
    # ---- keep only what the kernel will touch
    def sweep(self, L):
        sl = self.sl; lo = len(sl.xs) - 1
        need = {}; usedc = {}; self.org = org = {}
        def visit_succ(s, zs, par=None):
            if self.pool and scr(sl.dm, sl.Y, s, self.pool, zs): return
            cz = pickMin(self.seed, zs, self.syms); h = hk(self.seed, cz); key = tuple(sorted(cz))
            c = self.cuts.get(s, {})
            if h in c:
                sub = self.subs[c[h] & 255]
                if checkCutEntry(sub.dm, sub.roots, sub.L, s, cz, c[h]):
                    for j, sb in enumerate(self.subs):
                        hh = mkH(j, sb.dm, sb.roots, cz)
                        if hh != 255 and checkCutEntry(sb.dm, sb.roots, sb.L, s, cz, hh): self.free.add(j); return
                    usedc.setdefault(s, {})[h] = c[h]
                    return
            assert key in self.tab.get(s, {}), "sweep: missing state"
            if key in need.setdefault(s, {}): return
            need[s][key] = h; org[(s, key)] = (par, list(zs))
            if s > 0:
                dws = [self.deco(w) for w in key]
                for sc in nextD_cov(sl.dm, sl.mp, s - 1, max(s + 1 - len(dws), 0), dws):
                    visit_succ(s - 1, [x[0] for x in sc], key)
        for s in range(lo, L): visit_succ(s, list(sl.xs))
        return need, usedc

# ------------------------------------------------------------------ symmetries / iso moves
def transp_moves(i, j):
    if i > j: i, j = j, i
    tag = sum(1 << p for p in range(256) if p >> i & 1 and not p >> j & 1)
    return (tag, (1 << j) - (1 << i))

def perm_moves(sigma):
    """sigma: dict var->var (bijection on 0..5); moves realising W'(p)=W(sigma-action) as transpositions"""
    cur = list(range(6)); ms = []
    tgt = [sigma.get(v, v) for v in range(6)]
    # selection sort of positions: we need moves that send var v to tgt[v]
    pos = list(range(6))
    for v in range(6):
        if pos[v] != tgt[v]:
            u = pos.index(tgt[v])
            ms.append(transp_moves(PHYS[pos[v]], PHYS[pos[u]]))
            pos[v], pos[u] = pos[u], pos[v]
    return ms

def iso_moves(s2, s1):
    """moves ms with applyMoves ms d2 = d1, goal2 -> goal1, roots2 -> avail roots1; or None"""
    v2, v1 = s2.vars, s1.vars
    for perm in itertools.permutations(v1):
        sig = dict(zip(v2, perm))
        # complete sigma to a bijection of 0..5
        rest_src = [v for v in range(6) if v not in sig]; rest_dst = [v for v in range(6) if v not in sig.values()]
        sig.update(zip(rest_src, rest_dst))
        for ms in (perm_moves(sig), list(reversed(perm_moves(sig)))):
            if not all(moveOK256(p) for p in ms): continue
            if applyMoves(ms, s2.dm) != s1.dm or applyMoves(ms, s2.goal) != s1.goal: continue
            if all(availB(s1.dm, s1.roots, applyMoves(ms, r)) for r in s2.roots): return ms
    return None

SYMCAP = int(os.environ.get("GEN_SYMCAP", "128"))
def auto_syms(sl, cap=None):
    """the whole stabilizer of (dm, Y) inside the group of variable permutations and negations, as move lists"""
    cap = SYMCAP if cap is None else cap
    vs = [PHYS[i] for i in sl.vars]; n = len(vs)
    pts = [p for p in range(256) if tb(sl.dm, p)]
    out = []; seen = {tuple(pts)}
    for perm in itertools.permutations(range(n)):
        for neg in range(1 << n):
            def img(p):
                q = p
                for a in range(n): q &= ~(1 << vs[a])
                for a in range(n):
                    bit = (p >> vs[a]) & 1 ^ (neg >> a & 1)
                    q |= bit << vs[perm[a]]
                return q
            im = [img(p) for p in pts]
            if any(tb(sl.Y, p) != tb(sl.Y, q) for p, q in zip(pts, im)): continue
            if tuple(im) in seen: continue
            # moves: negations at the sources, then the permutation as transpositions
            ms = [(sum(1 << p for p in range(256) if not p >> vs[a] & 1), 1 << vs[a]) for a in range(n) if neg >> a & 1]
            cur = list(range(n)); tr = []
            for a in range(n):          # want var a at slot perm[a]
                b = cur.index(perm[a]) if False else None
            pos = {a: a for a in range(n)}  # pos[var] = slot it sits in now
            at = {a: a for a in range(n)}   # at[slot] = var there
            for a in range(n):
                t = perm[a]
                if pos[a] != t:
                    u = at[t]; sa = pos[a]
                    tr.append(transp_moves(vs[min(sa, t)], vs[max(sa, t)]))
                    at[sa], at[t] = u, a; pos[a], pos[u] = t, sa
            for cand in (ms + tr, ms + tr[::-1]):
                if all(moveOK256(q) for q in cand) and all(applyMoves(cand, 1 << p) == 1 << q for p, q in zip(pts, im)):
                    seen.add(tuple(im)); out.append(cand); break
            if len(out) >= cap: return out
    return out

def extract(T, sl, subs, s0):
    """re-run the search without symmetries at level s0 and turn the alive path into a circuit"""
    se = Search(sl, subs, [], 0)
    assert not se.root_ok(s0)
    vals = list(sl.xs); idx = {w: i for i, w in enumerate(vals)}; gates = []
    key = tuple(sorted(sl.xs)); s = s0
    while s > 0:
        nxt = se.alive[(s, key)]
        cur = set(key); new = [w for w in nxt if w not in cur]
        assert len(new) == 1; w = new[0]; d = sl.dm; g = None
        for a in key:
            if negD(d, a) == w: g = (2, idx[a], 0); break
            for b in key:
                if andD(d, a, b) == w: g = (0, idx[a], idx[b]); break
                if orD(d, a, b) == w: g = (1, idx[a], idx[b]); break
            if g: break
        gates.append(list(g)); idx[w] = len(vals); vals.append(w); key = nxt; s -= 1
    assert list(key) == [sl.Y]
    # check on the 64 real points
    fv = [sum(((p >> i) & 1) << p for p in range(64)) for i in range(6)]
    for op, a, b in gates:
        fv.append((fv[a] & fv[b]) if op == 0 else (fv[a] | fv[b]) if op == 1 else (~fv[a]) & ((1 << 64) - 1))
    assert fv[-1] == T, "extracted circuit wrong"
    return gates

POOL_ROUNDS = int(os.environ.get("GEN_POOL_ROUNDS", "4")); POOL_CAP = 32
def pick_pool(sl, se, pool, ncand=1500, nst=600, add=8):
    """greedy score codes (6 domain points) that kill the most tight table states"""
    rnd = random.Random(sl.X * 7919 + len(pool))
    tight = [list(k_) for s_, d_ in se.tab.items() for k_ in d_ if len(k_) == s_ + 1]
    if not tight: return []
    if len(tight) > nst: tight = rnd.sample(tight, nst)
    Yp = [p for p in range(256) if tb(sl.dm, p) and tb(sl.Y, p)]
    Np = [p for p in range(256) if tb(sl.dm, p) and not tb(sl.Y, p)]
    if len(Yp) < 2 or len(Np) < 2: return []
    def v6(pts, w):
        a, b, c, d, e, f = (tb(w, q) for q in pts)
        return value6(a, b, c, d, e, f)
    cands = []
    for _ in range(ncand):
        pts = (rnd.choice(Yp), rnd.choice(Yp), rnd.choice(Yp), rnd.choice(Np), rnd.choice(Np), rnd.choice(Np))
        vy = v6(pts, sl.Y)
        if vy == 0: continue
        kill = frozenset(i for i, ws in enumerate(tight) if sum(v6(pts, w) for w in ws) < vy)
        if kill: cands.append((kill, pts))
    out = []; covered = set()
    for _ in range(add):
        best = max(cands, key=lambda c: len(c[0] - covered), default=None)
        if best is None or len(best[0] - covered) < max(2, len(tight) // 200): break
        covered |= best[0]; a, b, c, d, e, f = best[1]
        code = a | b << 8 | c << 16 | d << 24 | e << 32 | f << 40
        assert all(scoreCheck(sl.dm, sl.Y, len(ws) - 1, ws, code) for i, ws in enumerate(tight) if i in best[0])
        out.append(code)
    return out

# ------------------------------------------------------------------ planning all slices
def plan(T, k, deadline):
    S = {X: Slice(T, X) for X in range(1, 64)}
    proven = {}       # X -> Slice with L and how
    canon = {}        # (size, canonical ftab) -> X
    def ckey(sl):
        n = len(sl.vars); ft = sl.ftab(); best = None
        for perm in itertools.permutations(range(n)):
            t = tuple(ft[sum(1 << perm[j] for j in range(n) if a >> j & 1)] for a in range(1 << n))
            if best is None or t < best: best = t
        return (n, best)
    for X in sorted(range(1, 64), key=lambda x: (popc(x), x)):
        sl = S[X]
        if sl.const() or not all(sl.essential(i) for i in sl.vars): continue
        if popc(X) == 1: continue  # a single variable: complexity 0 as a root, nothing to prove
        ck = ckey(sl)
        if ck in canon and X != 63:
            src = proven[canon[ck]]; ms = iso_moves(sl, src)
            if ms is not None:
                sl.L = src.L; sl.how = ("iso", src.X, ms); proven[X] = sl; continue
        # slice lower bound
        best = (0, None)
        for Xs, sub in proven.items():
            if Xs & ~X or Xs == X: continue
            extra = [i for i in sl.vars if not Xs >> i & 1]
            if all(sl.essential(i) for i in extra):
                if sub.L + len(extra) > best[0]: best = (sub.L + len(extra), Xs)
        subs = sorted([p for Xs, p in proven.items() if not Xs & ~X and Xs != X], key=lambda p: (-p.L, -popc(p.X)))
        syms = auto_syms(sl)
        lo = len(sl.xs) - 1
        target = k if X == 63 else None
        t1 = time.time()
        pool = []
        for rnd in range(POOL_ROUNDS + 1):
            for seed in range(3):
                se = Search(sl, subs, syms, seed, pool)
                s = lo
                try:
                    while True:
                        if time.time() > deadline: raise Fail("deadline in slice %d" % X)
                        if target is not None and s >= target: break
                        if not se.root_ok(s): break
                        s += 1
                    break
                except Fail as e:
                    if "collision" not in str(e) or seed == 2: raise
                    log("seed", seed, str(e)[:60])
            ntab = sum(len(v) for v in se.tab.values())
            if rnd == POOL_ROUNDS or ntab < 40 or len(pool) >= POOL_CAP: break
            new = pick_pool(sl, se, pool)
            if not new: break
            pool = pool + new
            log("slice %d pool round %d: table %d -> %d codes" % (X, rnd, ntab, len(pool)))
        L = s
        if target is not None and L < target:
            try:
                c = extract(T, sl, subs, L)
                os.makedirs(os.path.join(HERE, "found"), exist_ok=True)
                json.dump({"k": L, "circuit": c}, open(os.path.join(HERE, "found", "%d.json" % T), "w"))
                log("extracted %d-gate circuit -> found/%d.json" % (L, T))
            except Fail as e:
                if "collision" in str(e): raise
                log("extract failed", e)
            raise Fail("a circuit with %d gates exists for the full table (k=%d not minimal)" % (L, k))
        log("slice %2d vars=%d L=%d (slice bound %d) states=%d succ=%d syms=%d %.1fs" % (X, popc(X), L, best[0], sum(len(v) for v in se.tab.values()), se.nsucc, len(syms), time.time() - t1))
        if X != 63 and L <= lo and (best[1] is None or best[0] <= lo): continue
        if X != 63 and best[1] is not None and best[0] >= L:
            sl.L = best[0]; sl.how = ("slice", best[1]); proven[X] = sl
        else:
            sl.L = L; sl.how = ("search", se, syms); proven[X] = sl
        if X != 63:
            canon.setdefault(ck, X)
    return S, proven

# ------------------------------------------------------------------ emission
def hexn(v): return "0x%x" % v

def emit_section(sl, se, syms, need, usedc, armsX):
    X = sl.X; L = sl.L; o = []; sd = se.seed
    lo = len(sl.xs) - 1
    NN = {}; SB = {}; SW = {}; IDX = {}; DEC = {}
    ori_ = lambda zs: pickMin(sd, zs, syms)
    KW = max(1, len(syms).bit_length()); PS = 1 + KW; GT = {}; GB = {}
    def kof(raw, dec):
        for k in range(len(syms) + 1):
            img = raw if k == 0 else [applyMoves(syms[k - 1], w) for w in raw]
            if img == dec: return k
        raise AssertionError("symA: no move index")
    for s_ in sorted(need):
        items = sorted(need[s_].items(), key=lambda kv: kv[1])
        NN[s_] = len(items)
        for j_, (key, h) in enumerate(items): IDX[(s_, key)] = j_
    for s_ in sorted(need, reverse=True):
        pb = max(1, (NN.get(s_ + 1, 1) - 1).bit_length()); rows = []
        for key, h in sorted(need[s_].items(), key=lambda kv: kv[1]):
            j_ = IDX[(s_, key)]; par, zs = se.org[(s_, key)]
            if par is None:
                dec = ori_(list(sl.xs)); rows.append((j_, 1, kof(list(sl.xs), dec), 0, 0))
            else:
                P = DEC[(s_ + 1, par)]; Ps = set(P); w = [z for z in zs if z not in Ps]
                assert len(w) == 1; w = w[0]; rem = Ps - set(zs); g = None
                for ia, a in enumerate(P):
                    if negD(sl.dm, a) == w and rem <= {a}: g = (ia, ia, 2, int(a not in rem), 0); break
                    for ib, b in enumerate(P):
                        if ib == ia or not rem <= {a, b}: continue
                        if andD(sl.dm, a, b) == w: g = (ia, ib, 0, int(a not in rem), int(b not in rem)); break
                        if orD(sl.dm, a, b) == w: g = (ia, ib, 1, int(a not in rem), int(b not in rem)); break
                    if g: break
                assert g, "delta: no gate"
                ia, ib, op, ka, kb = g
                g12 = ia | ib << 4 | op << 8 | ka << 10 | kb << 11
                raw = step_py(sl.dm, P, g12 << 1); dec = ori_(raw); rows.append((j_, 0, kof(raw, dec), g12, IDX[(s_ + 1, par)]))
            assert sorted(dec) == list(key), "delta decode mismatch"
            DEC[(s_, key)] = dec
        al = sorted(set(r[3] for r in rows if not r[1])) or [0]; gi = {g: i for i, g in enumerate(al)}
        GB[s_] = max(1, (len(al) - 1).bit_length()); GT[s_] = sum(g << (12 * i) for i, g in enumerate(al))
        SW[s_] = PS + GB[s_] + pb
        for j_, rt, k, g12, pi in rows:
            code = rt | k << 1 | gi.get(g12, 0) << PS | pi << (PS + GB[s_])
            SB[(s_, j_ // 1024, j_ // 64 % 16)] = SB.get((s_, j_ // 1024, j_ // 64 % 16), 0) | code << (SW[s_] * (j_ % 64))
    SP = {}; NS = {}; KS = 16
    for s_ in sorted(need):
        hs = [h for _, h in sorted(need[s_].items(), key=lambda kv: kv[1])]
        NS[s_] = (len(hs) + KS - 1) // KS
        for q in range(NS[s_]):
            SP[(s_, q // 64)] = SP.get((s_, q // 64), 0) | hs[q * KS] << (32 * (q % 64))
    CN = {}; CH = {}; CV = {}; CB = {}; CW = {}; RC = 3
    for s in sorted(usedc):
        items = sorted(usedc[s].items())
        if not items: continue
        CN[s] = len(items)
        for b in range(1, 33):
            pf = [h >> (32 - b) for h, _ in items]; mx = 1; r = 1
            for a_, c_ in zip(pf, pf[1:]):
                r = r + 1 if a_ == c_ else 1; mx = max(mx, r)
            if mx <= RC: break
        CB[s] = b
        cs = []
        for h, hint in items:
            j, p_, bits = hint & 255, (hint >> 8) & 15, hint >> 12
            assert j < 8 and p_ < 8 and hint == j | p_ << 8 | bits << 12
            cs.append(j | p_ << 3 | bits << 6)
        CW[s] = max(c.bit_length() for c in cs)
        for i, (h, hint) in enumerate(items):
            CH[(s, i // 64)] = CH.get((s, i // 64), 0) | (h >> (32 - b)) << (b * (i % 64))
            CV[(s, i // 64)] = CV.get((s, i // 64), 0) | cs[i] << (CW[s] * (i % 64))
    def m1(name, d):
        r = ["def %s : Nat → Nat" % name] + ["  | %d => %d" % (a, v) for a, v in sorted(d.items())] + ["  | _ => 0"]
        return r
    def mh(name, d, ar):
        hdr = "def %s : %sNat" % (name, "Nat → " * ar)
        r = [hdr] + ["  | %s => %s" % (", ".join(map(str, kk)), hexn(v)) for kk, v in sorted(d.items()) if v] + ["  | %s => 0" % ", ".join(["_"] * ar)]
        return r
    fuelH = max([1] + [n.bit_length() for n in NN.values()]) + 1 if NN else 1
    fuelC = (max(CN.values()).bit_length() + 1) if CN else 1
    o.append("namespace S_%d" % X)
    o.append("def pairsG : List (Nat × Nat) := [%s]" % ", ".join("(%d, %d)" % p for p in sl.pairs))
    o.append("def r1sG : List Nat := [%s]" % ", ".join(map(str, sl.r1)))
    o.append("def r2sG : List Nat := [%s]" % ", ".join(map(str, sl.r2)))
    o.append("def mpG : Nat := %s" % hexn(sl.mp))
    o.append("def pool6G : List Nat := [%s]" % ", ".join(map(str, se.pool)))
    o.append("def xsM : List Nat := roots_%d.map (· &&& dom_%d)" % (X, X))
    o.append("def goalM : Nat := goal_%d &&& dom_%d" % (X, X))
    o += m1("NN", NN)
    o += mh("stateB", SB, 3)
    o += m1("stateW", SW)
    o += mh("GT", {(k_,): v_ for k_, v_ in GT.items()}, 1)
    o += m1("GB", GB)
    o.append("def symsG : List (List (Nat × Nat)) := [%s]" % ", ".join("[" + ", ".join("(%s, %d)" % (hexn(t_), d_) for t_, d_ in ms) + "]" for ms in syms))
    o.append("def ori (zs : List Nat) : List Nat := pickMin %d zs symsG zs (hk %d zs)" % (sd, sd))
    o.append("def symA (k : Nat) (zs : List Nat) : List Nat := if k == 0 then zs else zs.map (applyMoves (symsG.getD (k - 1) []))")
    o.append("def SF : Nat → Nat → Nat → List Nat")
    o.append("  | 0, _, _ => []")
    o.append("  | f + 1, s, j =>")
    o.append("    let c := fld (stateB s (j / 1024) (j / 64 % 16)) (stateW s) (j % 64)")
    o.append("    if c &&& 1 == 1 then symA ((c >>> 1) &&& %d) xsM else symA ((c >>> 1) &&& %d) (stepS dom_%d (frcN (c >>> (%d + GB s)) (SF f (s + 1))) (fld (GT s) 12 ((c >>> %d) &&& ((1 <<< GB s) - 1)) <<< 1))" % ((1 << KW) - 1, (1 << KW) - 1, X, PS, PS))
    o.append("def S (s j : Nat) : List Nat := frcN j (SF %d s)" % (L + 2))
    o.append("def SS (s j : Nat) : List Nat := S s j")
    o.append("def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))")
    o.append("theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl")
    o.append("")
    o.append("def htAt (s i : Nat) : Nat := frcN i (fun i => hk %d (S s i))" % sd)
    o += m1("NS", NS)
    o += mh("SP", SP, 2)
    o.append("def spAt (s q : Nat) : Nat := fld (SP s (q / 64)) 32 (q % 64)")
    o.append("def idxH (s h : Nat) : Nat := let q := bsr (spAt s) h %d 0 (NS s); bsr (htAt s) h %d (q * %d) (min (q * %d + %d) (NN s))" % (fuelH, KS.bit_length() + 1, KS, KS, KS))
    o.append("def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk %d zs)" % sd)
    o += m1("CN", CN)
    o += mh("CH", CH, 2)
    o += mh("CV", CV, 2)
    o += m1("CB", CB)
    o += m1("CW", CW)
    o.append("def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) (CB s) (i % 64)")
    o.append("def cvAt (s i : Nat) : Nat := let c := fld (CV s (i / 64)) (CW s) (i % 64); (c &&& 7) ||| (((c >>> 3) &&& 7) <<< 8) ||| ((c >>> 6) <<< 12)")
    o.append("def cidxH (s h : Nat) : Nat := bsr (chAt s) (h >>> (32 - CB s)) %d 0 (CN s)" % fuelC)
    o.append("def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk %d zs)" % sd)
    o.append("def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=")
    o.append("  match hint &&& 255 with")
    for i, (Xs, Ls) in enumerate(armsX):
        o.append("  | %d => checkCutEntry dom_%d roots_%d %d s ws hint" % (i, Xs, Xs, Ls))
    o.append("  | _ => false")
    o.append("def armL : List (Nat × Nat × List Nat) := [%s]" % ", ".join("(%d, dom_%d, roots_%d)" % (i, Xs, Xs) for i, (Xs, Ls) in enumerate(armsX)))
    o.append("def cutK (s : Nat) (ws : List Nat) : Bool := armL.any (fun a => checkCutByIdx s ws (mkH a.1 a.2.1 a.2.2 ws))")
    o.append("def cutHitH (s h : Nat) (ws : List Nat) : Bool :=")
    o.append("  let i := cidxH s h")
    o.append("  !(foundH SS NN htAt idxH s h ws) && ((List.range %d).any (fun k => chAt s (i - k) == h >>> (32 - CB s) && checkCutByIdx s ws (cvAt s (i - k))) || cutK s ws)" % RC)
    o.append("")
    o.append("def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk %d ws) ws" % sd)
    o.append("")
    o.append("theorem ccb_sound {u ys hint} (hc : checkCutByIdx u ys hint = true) : ¬ RunD dom_%d goalM u ys := by" % X)
    o.append("  unfold checkCutByIdx at hc")
    o.append("  split at hc")
    for Xs, Ls in armsX:
        o.append("  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_%d _ hc" % Xs)
    o.append("  · contradiction")
    o.append("theorem cutHitH_sound {u ys} (h : cutHitH u (hk %d ys) ys = true) : ¬ RunD dom_%d goalM u ys := by" % (sd, X))
    o.append("  unfold cutHitH at h")
    o.append("  simp only [Bool.and_eq_true, Bool.or_eq_true] at h")
    o.append("  rcases h.2 with h | h")
    o.append("  · obtain ⟨k, -, hj⟩ := List.any_eq_true.1 h")
    o.append("    simp only [Bool.and_eq_true] at hj")
    o.append("    exact ccb_sound hj.2")
    o.append("  · unfold cutK at h")
    o.append("    obtain ⟨a, -, hj⟩ := List.any_eq_true.1 h")
    o.append("    exact ccb_sound hj")
    o.append("theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_%d goalM u ys := cutHitH_sound h" % X)
    o.append("")
    o.append("theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_%d == dom_%d) && (applyMoves ms goalM == goalM)) = true := by decide +kernel" % (X, X))
    o.append("theorem ori_ok {u ys} (h : RunD dom_%d goalM u ys) : RunD dom_%d goalM u (ori ys) :=" % (X, X))
    o.append("  pickMin_runD %d ys h symsG ys (hk %d ys) symsG_ok h" % (sd, sd))
    o.append("")
    o.append("def Z (s : Nat) := bar dom_%d goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori %d pool6G cutHitH s" % (X, sd))
    for s in range(L):
        n = NN.get(s, 0)
        if n == 0:
            o.append("private theorem z%d : ∀ i, 0 ≤ i → i < 0 → Z %d i = true := by omega" % (s, s)); continue
        CK = int(os.environ.get("GEN_CHUNK", "256"))
        if n <= CK:
            o.append("set_option maxRecDepth 40000 in"); o.append("set_option maxHeartbeats 0 in")
            o.append("private theorem z%d : ∀ i, 0 ≤ i → i < %d → Z %d i = true := span_ok (by decide +kernel : span (Z %d) %d 0 = true)" % (s, n, s, s, n)); continue
        names = []
        for a in range(0, n, CK):
            b = min(n, a + CK)
            o.append("set_option maxRecDepth 40000 in"); o.append("set_option maxHeartbeats 0 in")
            o.append("theorem c%d_%d : span (Z %d) %d %d = true := by decide +kernel" % (s, a, s, b - a, a))
            names.append("(span_ok c%d_%d)" % (s, a))
        def tree(xs):
            if len(xs) == 1: return xs[0]
            h_ = len(xs) // 2
            return "(range_split %s %s)" % (tree(xs[:h_]), tree(xs[h_:]))
        tr = tree(names)
        o.append("private theorem z%d : ∀ i, 0 ≤ i → i < %d → Z %d i = true := %s" % (s, n, s, tr))
    o.append("theorem checked (s : Nat) (hs : s ≤ %d) : ∀ i < NN s, Z s i = true := by" % (L - 1))
    o.append("  interval_cases s")
    for s in range(L):
        o.append("  · exact fun i hi => z%d i (Nat.zero_le i) hi" % s)
    o.append("def RootG (s : Nat) : Bool :=")
    o.append("  scr dom_%d goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)" % X)
    o.append("")
    o.append(TPL_B.replace("@X@", str(X)).replace("@CNT@", str(L - lo)).replace("@LO@", str(lo)).replace("@LEN@", str(lo + 1)).replace("@CAP@", str(L - 1)).replace("@L@", str(L)).rstrip("\n"))
    o.append("")
    o.append("end S_%d" % X)
    o.append("")
    o.append("theorem low_%d : Lower dom_%d roots_%d goal_%d %d := S_%d.noCircuit" % (X, X, X, X, L, X))
    return o, dict(D=0, NN=NN, CN=CN)

TPL_A = """def wireSAt (i : Nat) : Nat := if i < @D@ then wireAt i else 0
def wireDAt (i : Nat) : Nat × Nat × Nat := let w := wireSAt i; (w, projBit r1sG w, projBit r2sG w)
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < @D@ then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := rfl
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids @W@ 0) :: stateWiresD n (ids >>> @W@)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids @W@ 0) :: stateWiresS n (ids >>> @W@)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _
"""

TPL_B = """set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG @CNT@ @LO@ = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ @CAP@) (h : RunD dom_@X@ goalM s xsM) : False := by
  have hmin : @LO@ ≤ s := by
    have hl := run_len h; change @LEN@ ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_@X@ roots_@X@ goal_@X@ @L@ := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_@X@ goal_@X@ := by
    have h0 : isConstB dom_@X@ goal_@X@ = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction
"""

def g1(d, rs, m):
    """first single gate over the roots rs giving m on d (kernel order: a, then not, then and/or with b): instr code"""
    n = len(rs)
    for a in range(n):
        if negD(d, rs[a]) == m: return 2 | a << 2
        for b in range(n):
            if andD(d, rs[a], rs[b]) == m: return 0 | a << 2 | b << 6
            if orD(d, rs[a], rs[b]) == m: return 1 | a << 2 | b << 6
    return None
def mkH(j, d, rs, ws):
    """kernel-side cut hint: every target one gate from the roots"""
    ts = []
    for w in ws:
        m = w & d
        if m == 0 or m == d or any((r & d) == m for r in rs) or m in ts: continue
        ts.append(m)
    bits = 0
    for t, m in enumerate(ts):
        c = g1(d, rs, m)
        if c is None or t >= 4: return 255
        bits |= c << (10 * t)
    return j | len(ts) << 8 | bits << 12

KDEF = r'''def frcN {α : Sort _} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def g1b (d m x : Nat) (rs : List Nat) (a b : Nat) : Nat → Nat
  | 0 => 1023
  | f + 1 =>
    let y := rs.getD b 0
    if andD d x y == m then (a <<< 2) ||| (b <<< 6)
    else if orD d x y == m then 1 ||| (a <<< 2) ||| (b <<< 6)
    else g1b d m x rs a (b + 1) f
def g1a (d m : Nat) (rs : List Nat) (n a : Nat) : Nat → Nat
  | 0 => 1023
  | f + 1 =>
    let x := rs.getD a 0
    if negD d x == m then 2 ||| (a <<< 2)
    else
      let r := g1b d m x rs a 0 n
      if r != 1023 then r else g1a d m rs n (a + 1) f
def tgts (d : Nat) (rs : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | w :: ws, acc =>
    let m := w &&& d
    if m == 0 || m == d || rs.any (fun r => r &&& d == m) || acc.contains m then tgts d rs ws acc
    else tgts d rs ws (m :: acc)
def stepS (d : Nat) (par : List Nat) (c : Nat) : List Nat :=
  let a := par.getD ((c >>> 1) &&& 15) 0
  let b := par.getD ((c >>> 5) &&& 15) 0
  let op := (c >>> 9) &&& 3
  let w := if op == 2 then negD d a else if op == 1 then orD d a b else andD d a b
  w :: ((if (c >>> 11) &&& 1 == 1 then [a] else []) ++ (if (c >>> 12) &&& 1 == 1 then [b] else []) ++ (par.erase a).erase b)
def mkH (j d : Nat) (rs ws : List Nat) : Nat :=
  let ts := tgts d rs ws []
  let cs := ts.map (fun m => g1a d m rs rs.length 0 rs.length)
  if ts.length > 4 || cs.contains 1023 then 255
  else j ||| (ts.length <<< 8) ||| (cs.foldr (fun c acc => c ||| (acc <<< 10)) 0 <<< 12)
'''

def step_py(d, par, c):
    a = par[(c >> 1) & 15]; b = par[(c >> 5) & 15]; op = (c >> 9) & 3
    w = negD(d, a) if op == 2 else orD(d, a, b) if op == 1 else andD(d, a, b)
    rest = erase(erase(par, a), b)
    return [w] + ([a] if (c >> 11) & 1 else []) + ([b] if (c >> 12) & 1 else []) + rest

def runs64():
    U = [p for p in range(256) if p & ZM == 0]; rs = []
    for off, p in enumerate(U):
        if rs and rs[-1][0] + rs[-1][1] == p: rs[-1][1] += 1
        else: rs.append([p, 1, off])
    return U, rs
def gather64(w):
    U, _ = runs64(); return sum(((w >> p) & 1) << i for i, p in enumerate(U))
def spr_def():
    _, rs = runs64()
    return "def sprW (x : Nat) : Nat := " + " ||| ".join("(((x >>> %d) &&& %d) <<< %d)" % (off, (1 << ln) - 1, st) for st, ln, off in rs)

def flatten_ns(text):
    """one column-0 namespace per file (pnp_lint): S_X blocks become SX_-prefixed names"""
    out = []; pos = 0; ren = {}
    for m in re.finditer(r"^namespace S_(\d+)\n(.*?)^end S_\1\n", text, re.M | re.S):
        X, body = m.group(1), m.group(2)
        names = sorted(set(re.findall(r"^(?:private )?(?:def|theorem|abbrev|lemma) ([A-Za-z_][A-Za-z0-9_']*)", body, re.M)), key=len, reverse=True)
        pat = re.compile(r"(?<![A-Za-z0-9_.'])(%s)(?![A-Za-z0-9_'])" % "|".join(map(re.escape, names)))
        out.append(text[pos:m.start()]); out.append(pat.sub(lambda q: "S%s_%s" % (X, q.group(1)), body)); pos = m.end()
        ren[X] = names
    out.append(text[pos:]); t = "".join(out)
    t = re.sub(r"\bS_(\d+)\.([A-Za-z_][A-Za-z0-9_']*)", r"S\1_\2", t)
    return t

def build(N, T, k, gates, deadline):
    S, proven = plan(T, k, deadline)
    # which slices are needed: start from 63, follow dependencies
    order = []; needed = set()
    sec_out = {}
    def need(X):
        if X in needed: return
        sl = proven[X]
        if sl.how[0] == "iso": need(sl.how[1])
        elif sl.how[0] == "slice": need(sl.how[1])
        else:
            se = sl.how[1]
            nd, uc = se.sweep(sl.L)
            used_idx = sorted(set(h & 255 for s in uc for h in uc[s].values()) | se.free)
            remap = {j: i for i, j in enumerate(used_idx)}
            uc2 = {s: {h: (hint & ~255) | remap[hint & 255] for h, hint in d.items()} for s, d in uc.items()}
            arms = [(se.subs[j].X, se.subs[j].L) for j in used_idx]
            for Xs, _ in arms: need(Xs)
            sec_out[X] = (nd, uc2, arms)
        needed.add(X); order.append(X)
    need(63)
    ref = open(REF).read().split("\n")
    head = "\n".join(ref[:2055]).replace("V_meta_9946__k10", "V_meta_%s__k%d" % (N, k))
    o = [head, "", KDEF]
    for X in order:
        sl = proven[X]
        o.append("def dom_%d : Nat := %s" % (X, hexn(sl.dm)))
        o.append("def goal_%d : Nat := %s" % (X, hexn(sl.goal)))
        o.append("def roots_%d : List Nat := [%s]" % (X, ", ".join("xs256.getD %d 0" % PHYS[i] for i in sl.vars)))
        o.append("")
    stats = {}
    for X in order:
        sl = proven[X]
        if sl.how[0] == "iso":
            src = sl.how[1]; ms = sl.how[2]
            o.append("def isoMv_%d : List (Nat × Nat) := [%s]" % (X, ", ".join("(%s, %d)" % (hexn(t_), d_) for t_, d_ in ms)))
            o.append("theorem low_%d : Lower dom_%d roots_%d goal_%d %d :=" % (X, X, X, X, sl.L))
            o.append("  lower_iso isoMv_%d (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_%d" % (X, src))
            o.append("")
        elif sl.how[0] == "slice":
            Xs = sl.how[1]; sub = proven[Xs]
            singles = []
            for i in sl.vars:
                if Xs >> i & 1: continue
                b = 1 << PHYS[i]
                u = next(u for u in range(256) if tb(sl.dm, u) and not u & b and tb(sl.goal, u) != tb(sl.goal, u | b))
                singles.append("(%s, %d, %d)" % (hexn(XS256[PHYS[i]] & sl.dm), u, u | b))
            o.append("theorem low_%d : Lower dom_%d roots_%d goal_%d %d :=" % (X, X, X, X, sl.L))
            o.append("  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
            o.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel)")
            o.append("    [%s] (by decide +kernel) (by decide +kernel) low_%d" % (", ".join(singles), Xs))
            o.append("")
        else:
            nd, uc, arms = sec_out[X]
            lines, st = emit_section(sl, sl.how[1], sl.how[2], nd, uc, arms)
            stats[X] = st
            o += lines; o.append("")
    full = proven[63]
    goalR = sum(1 << p for p in range(256) if T >> (p & 63) & 1)
    domR = (1 << 64) - 1; rootsR = XS256[:6]
    # real var i -> physical PHYS[i] (vars 6,7 -> 0,1), as transpositions
    pos = list(range(8)); tgt = PHYS + [v for v in range(8) if v not in PHYS]; msR = []
    cur = list(range(8))   # cur[v] = where real var v currently sits
    for v in range(8):
        if cur[v] != tgt[v]:
            u = cur.index(tgt[v]); msR.append(transp_moves(cur[v], cur[u])); cur[v], cur[u] = cur[u], cur[v]
    for cand in (msR, list(reversed(msR))):
        if all(moveOK256(q) for q in cand) and applyMoves(cand, domR) == full.dm and applyMoves(cand, goalR) == full.goal \
           and all(availB(full.dm, full.roots, applyMoves(cand, r)) for r in rootsR):
            msR = cand; break
    else: raise Fail("final iso moves")
    o.append("def domR : Nat := %s" % hexn(domR))
    o.append("def goalR : Nat := %s" % hexn(goalR))
    o.append("def rootsR : List Nat := [%s]" % ", ".join("xs256.getD %d 0" % i for i in range(6)))
    o.append("def isoMvR : List (Nat × Nat) := [%s]" % ", ".join("(%s, %d)" % (hexn(t_), d_) for t_, d_ in msR))
    o.append("theorem lowR : Lower domR rootsR goalR %d :=" % k)
    o.append("  lower_iso isoMvR (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63")
    o.append("")
    tail = "\n".join(ref[3087:])
    for a_, b_ in (("dom_63", "domR"), ("roots_63", "rootsR"), ("goal_63", "goalR"), ("low_63", "lowR")): tail = tail.replace(a_, b_)
    TT = "18374403832151735976"
    tail = tail.replace(TT, str(T)).replace("V_meta_9946__k10", "V_meta_%s__k%d" % (N, k))
    tail = tail.replace("goal_63 10 hT6", "goal_63 %d hT6" % k).replace("goalR 10 hT6", "goalR %d hT6" % k).replace("t → 10 ≤ t", "t → %d ≤ t" % k)
    tail = tail.replace("tableIndex x)) 10 :=", "tableIndex x)) %d :=" % k).replace("tableIndex x)) 10 ∧", "tableIndex x)) %d ∧" % k)
    names = {0: "and", 1: "or", 2: "not"}
    gs = ", ".join("⟨PEqualNP.CircuitLowerBounds.GateOp.%s, [%s]⟩" % (names[op], "%d" % a if op == 2 else "%d, %d" % (a, b)) for op, a, b in gates)
    witl = "def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[%s], %d⟩" % (gs, 6 + len(gates) - 1)
    tl = tail.split("\n")
    tl = [witl if l.startswith("def wit :") else l for l in tl]
    o.append("\n".join(tl))
    return flatten_ns("\n".join(o)), order, stats, proven

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("N"); ap.add_argument("T", type=int); ap.add_argument("k", type=int)
    ap.add_argument("--gates", required=True, help="json [[op,a,b],...] (op 0 and, 1 or, 2 not) or {k, circuit}")
    ap.add_argument("--out", default=os.path.join(HERE, "out")); ap.add_argument("--tl", type=float, default=600)
    a = ap.parse_args()
    g = a.gates
    g = json.load(open(g)) if os.path.exists(g) else json.loads(g)
    if isinstance(g, dict): g = g["circuit"]
    from_vals = [sum(((p >> i) & 1) << p for p in range(64)) for i in range(6)]
    for op, x, y in g:
        from_vals.append((from_vals[x] & from_vals[y]) if op == 0 else (from_vals[x] | from_vals[y]) if op == 1 else (~from_vals[x]) & ((1 << 64) - 1))
    if from_vals[-1] != a.T: raise SystemExit("BADUB: circuit does not compute T")
    if len(g) != a.k: raise SystemExit("BADUB: circuit has %d gates, k=%d" % (len(g), a.k))
    k = a.k; ci = 0; t0 = time.time()
    while True:
        set_phys(PHYS_CAND[ci])
        try:
            text, order, stats, proven = build(a.N, a.T, k, g, t0 + a.tl); break
        except Fail as e:
            fp = os.path.join(HERE, "found", "%d.json" % a.T)
            if "gates exists" in str(e) and os.path.exists(fp):
                d = json.load(open(fp)); k, g = d["k"], d["circuit"]; log("retrying with the extracted k =", k); continue
            if "collision" in str(e) and ci + 1 < len(PHYS_CAND):
                ci += 1; log("embedding", PHYS_CAND[ci], "after", str(e)[:50]); continue
            raise SystemExit("FAIL: %s" % e)
    a.k = k
    nb = len((text + "\n").encode())
    if nb >= 524288 and not os.environ.get("GEN_BIG"): raise SystemExit("FAIL: file would be %d bytes >= 524288 (repo limit)" % nb)
    os.makedirs(a.out, exist_ok=True)
    path = os.path.join(os.path.abspath(a.out), "V_meta_%s__k%d.lean" % (a.N, a.k))
    open(path, "w").write(text + "\n")
    log("wrote", path, "lines", text.count("\n") + 1, "slices", order, "sections", {X: (st["D"], sum(st["NN"].values()), sum(st["CN"].values())) for X, st in stats.items()})
    print(path)

if __name__ == "__main__":
    main()
