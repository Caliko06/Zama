#!/usr/bin/env python3
"""c4enggen.py row.json out_dir : prove 'Ten-vertex C4-free <E>: ... needs at least N gates' with the
Sol/Live search engine (adapted by koolkao from L_meta_1673, Trey Kind, Apache-2.0). Template = engine file for L-meta-136096;
graph data (point pairs, masks, segments, restriction bound tables) regenerated per unit."""
import sys, json, re, os, itertools, random
TPL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "templates", "c4eng.lean")

def vc(F):
    vs = sorted({x for e in F for x in e})
    for k in range(len(vs) + 1):
        for C in itertools.combinations(vs, k):
            if all(a in C or b in C for a, b in F): return k

def lean_nat(v):
    ch = []
    while v: ch.append(v & (2**64 - 1)); v >>= 64
    if not ch: return "0x0"
    ch.reverse()
    s = hex(ch[0])
    for c in ch[1:]: s = f"Nat.lor (Nat.shiftLeft ({s}) 64) {hex(c)}" if s.startswith("Nat") else f"Nat.lor (Nat.shiftLeft ({s}) 64) {hex(c)}"
    return s

def build(E, low64):
    n = 10
    f = lambda x: any(x >> a & 1 and x >> b & 1 for a, b in E)
    neg = [y for y in range(1 << n) if not f(y)]
    mis = [y for y in neg if all(f(y | 1 << v) for v in range(n) if not y >> v & 1)]
    edges = sorted((1 << a | 1 << b) for a, b in E)
    P = set()
    for y in neg:
        for v in range(n):
            if not y >> v & 1 and f(y | 1 << v): P.add((y | 1 << v, y))
    for x in edges:
        P.add((x, 0))
        for y in mis: P.add((x, y))
    xs = sorted({x for x, _ in P}); ys = sorted({y for _, y in P})
    pts = list(low64)                 # (x, y) per index; y None = single point
    pts = [(x, 0) for x in low64]
    AA = 0; HX = 0; HY = 0; segX = []; segY = []
    pad = 63
    def put(pairs, segs):
        nonlocal AA, pad
        out = 0
        for p in pairs:
            AA |= 1 << len(pts); pts.append(p)
        newpad = len(pts); pts.append((0, 0))
        segs.append((pad, newpad)); pad = newpad
        return newpad
    for x in xs:
        HX |= 1 << put(sorted([p for p in P if p[0] == x], key=lambda p: p[1]), segX)
    for y in ys:
        HY |= 1 << put(sorted([p for p in P if p[1] == y], key=lambda p: p[0]), segY)
    NN = len(pts)
    raw = []
    for v in range(n):
        w = 0
        for i, (x, y) in enumerate(pts):
            if x >> v & 1: w |= 1 << i
            if y >> v & 1: w |= 1 << (NN + i)
        raw.append(w)
    TG = sum(1 << i for i, (x, y) in enumerate(pts) if i < 64 or AA >> i & 1)
    assert all(f(x) for x in low64)
    # restriction bound tables
    def bound(Z):
        F = [e for e in E if not (Z >> e[0] & 1 or Z >> e[1] & 1)]
        return len(F) + vc(F) - 1 if F else 0
    adj = {v: {b if a == v else a for a, b in E if v in (a, b)} for v in range(n)}
    rt3 = sorted((1 << a | 1 << b | 1 << c, bound(1 << a | 1 << b | 1 << c)) for a, b, c in itertools.combinations(range(n), 3))
    def keep(cands, T):   # drop Z dominated by a listed strict superset with bound >= bound(Z)
        return sorted((Z, l) for Z, l in cands if not any(Z & Y == Z and Z != Y and m >= l for Y, m in T))
    rt2 = keep([(1 << a | 1 << b, bound(1 << a | 1 << b)) for a, b in itertools.combinations(range(n), 2)], rt3)
    rt1 = keep([(1 << v, bound(1 << v)) for v in range(n)], rt2 + rt3)
    return dict(NN=NN, AA=AA, HX=HX, HY=HY, raw=raw, TG=TG, segX=segX, segY=segY, rt1=rt1, rt2=rt2, rt3=rt3)


# the 64 single positive rows of the L-meta-136096 certificate (koolkao); reused when positive, else seeded random positives
LOW64 = [725, 429, 79, 909, 734, 726, 453, 367, 743, 473, 211, 125, 379, 338, 965, 823, 692, 986, 443, 493, 808, 478, 799, 741, 346, 1021, 402, 966, 927, 655, 1000, 894, 558, 438, 446, 727, 978, 395, 15, 731, 705, 565, 748, 707, 286, 887, 895, 127, 764, 383, 717, 733, 758, 699, 291, 973, 396, 625, 945, 599, 570, 877, 475, 47]

SO = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
def root(N):
    b = "".join(f"{SO}theorem root_{t} : chk [] rt 0 {N - 1} {t} FF 1 = false := by decide +kernel\n" for t in range(4))
    hs = list(range(4, N))
    b += f"{SO}theorem root_hi : okT [] rt 0 {N} {hs} = true := by decide +kernel\n"
    b += f"{SO}lemma rtL : rt.all (fun e => Nat.ble {N} (e.2 + 16)) = true := by decide +kernel\n"
    b += (f"lemma iroot : Imp [] 0 {N} := imp_ts (Or.inl rfl) root_p (fun e he => Nat.le_of_ble_eq_true (List.all_eq_true.1 rtL e he)) ir (fun t ht => by\n"
          "  have h := root_hi\n"
          "  simp only [okT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h\n"
          f"  obtain ⟨{', '.join(f'h{i}' for i in hs)}⟩ := h\n"
          "  interval_cases t\n")
    b += "".join(f"  · exact one root_{t}\n" for t in range(4))
    b += "".join(f"  · exact one h{i}\n" for i in hs)
    return b.rstrip("\n") + ")"

def emit(row, out):
    st = " ".join(row["statement"].split()); name = row["module"].rsplit(".", 1)[-1]
    m = re.fullmatch(r"∀ t : ℕ, PEqualNP\.MetaComplexity\.HasCircuitSize 10 \(fun x : Fin 10 → Bool => (.*)\) t → (\d+) ≤ t", st)
    if not m: print("SKIP statement shape"); sys.exit(2)
    body, N = m.group(1), int(m.group(2))
    E = [tuple(map(int, p)) for p in re.findall(r"\(x (\d) && x (\d)\)", body)]
    if " || ".join(f"(x {a} && x {b})" for a, b in E) != body: print("SKIP body shape"); sys.exit(2)
    if N != len(E) + vc(E) - 1: print("SKIP N != |E|+vc-1"); sys.exit(3)
    if N > int(os.environ.get("C4ENG_MAXN", "16")):   # N=16 Lean rc=0 147 s, peak > 8.7 GB (L-meta-136112, Air); N>=17 untested
        print(f"SKIP N={N} above C4ENG_MAXN"); sys.exit(4)
    f = lambda x: any(x >> a & 1 and x >> b & 1 for a, b in E)
    low = [x for x in LOW64 if f(x)]
    rng = random.Random(name)
    while len(low) < 64:
        x = rng.randrange(1024)
        if f(x) and x not in low: low.append(x)
    d = build(E, low)
    nats = [d["AA"], d["HX"], d["HY"]] + d["raw"] + [d["TG"]]
    ef = f"(rawP.getD {E[0][0]} 0 &&& rawP.getD {E[0][1]} 0)"
    for a, b in E[1:]: ef = f"({ef} ||| (rawP.getD {a} 0 &&& rawP.getD {b} 0))"
    t = open(TPL).read()
    rep = {"@@BIGNATS@@": "\n".join(f"def bigNat_{i} : Nat := {lean_nat(v)}" for i, v in enumerate(nats)),
           "@@NN@@": str(d["NN"]), "@@segsX@@": str(d["segX"]), "@@segsY@@": str(d["segY"]),
           "@@rt1@@": str(d["rt1"]), "@@rt2@@": str(d["rt2"]), "@@rt3@@": str(d["rt3"]),
           "@@ROOT@@": root(N), "@@N@@": str(N), "@@FBODY@@": body, "@@EF@@": ef, "@@STMT@@": st, "@@NAME@@": name}
    for k, v in rep.items(): t = t.replace(k, v)
    os.makedirs(out, exist_ok=True); p = os.path.join(out, name + ".lean"); open(p, "w").write(t)
    print(f"OK {p} k={N}")

if __name__ == "__main__":
    row = json.load(open(sys.argv[1])); g = (row.get("gaps") or row.get("checked") or [None])[0] or row
    emit(g, sys.argv[2])
