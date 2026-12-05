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

def hx(v): return hex(v)

def checks(d, N, P=12, heavy=3):
    """Split kernel checks: one theorem per restriction entry (light), per NOT-count t for heavy entries
    (bound >= N - heavy) and root, and per top-gate hash slice (P parts of the MM residues) for heavy t <= L - 13."""
    MM = 214; FF = (1 << MM) - 1
    out = []
    o = SO
    out.append("""lemma impM {T : List (ℕ × ℕ)} {Z L : ℕ} (hp : pOk Z (pr T Z) = true) (hL : (pr T Z).all (fun x => Nat.ble L (x.2 + 16)) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2)
    (h : ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] (pr T Z) Z (L - 1) t p.1 p.2 = false) : Imp [] Z L :=
  imp_of (Or.inl rfl) hp (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 hL x hx)) (fun e' h' => hT e' (List.mem_of_mem_filter h')) (Or.inr h)
lemma okOne {T : List (ℕ × ℕ)} {e : ℕ × ℕ} (h : okE [] (pr T e.1) e = true) (hT : ∀ e ∈ T, Imp [] e.1 e.2) : Imp [] e.1 e.2 :=
  imp_okE (Or.inl rfl) h (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma fa_nil : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2 := fun _ h => nomatch h
lemma fa_cons {e : ℕ × ℕ} {l : List (ℕ × ℕ)} (h1 : Imp [] e.1 e.2) (h2 : ∀ e ∈ l, Imp [] e.1 e.2) : ∀ x ∈ e :: l, Imp [] x.1 x.2 :=
  List.forall_mem_cons.2 ⟨h1, h2⟩
lemma m1 {Q : List (ℕ × ℕ)} {Z K t : ℕ} (h : chk [] Q Z K t FF 1 = false) : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] Q Z K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
""")
    def entry(name, Z, L, T, hT, split_t, parts):
        if not split_t:
            out.append(f"{o}theorem c_{name} : okE [] (pr {T} {Z}) ({Z}, {L}) = true := by decide +kernel\n")
            return f"okOne (e := ({Z}, {L})) c_{name} {hT}"
        cases = []
        t_cut = max(3, L - 13)
        for t in range(L):
            pc = parts if t <= t_cut else (max(1, parts // 2) if t == t_cut + 1 and L >= 17 else 1)
            if pc <= 1:
                out.append(f"{o}theorem c_{name}_{t} : chk [] (pr {T} {Z}) {Z} {L - 1} {t} FF 1 = false := by decide +kernel\n")
                cases.append(f"  · exact m1 c_{name}_{t}")
            else:
                Ms = []
                for i in range(pc):
                    H = sum(1 << r for r in range(MM) if r % pc == i); ph = 1 if i == 0 else 0
                    out.append(f"{o}theorem c_{name}_{t}_{i} : chk [] (pr {T} {Z}) {Z} {L - 1} {t} {hx(H)} {ph} = false := by decide +kernel\n")
                    Ms.append((H, ph))
                ml = "[" + ", ".join(f"({hx(H)}, {ph})" for H, ph in Ms) + "]"
                cases.append(f"  · exact ⟨{ml}, by decide +kernel, fun p hp => by\n"
                             f"      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n"
                             f"      rcases hp with {' | '.join(['rfl'] * pc)}\n"
                             + "".join(f"      · exact c_{name}_{t}_{i}\n" for i in range(pc)).rstrip("\n") + "⟩")
        out.append(f"{o}theorem p_{name} : pOk {Z} (pr {T} {Z}) = true ∧ (pr {T} {Z}).all (fun x => Nat.ble {L} (x.2 + 16)) = true := by decide +kernel\n")
        out.append(f"theorem e_{name} : Imp [] {Z} {L} := impM (T := {T}) p_{name}.1 p_{name}.2 {hT} (fun t ht => by\n  interval_cases t\n" + "\n".join(cases) + ")\n")
        return f"e_{name}"
    def lst(lname, rows, T, hT):
        # Batch light entries (L < 14) into a single List.all kernel call to eliminate ~150x declaration overhead!
        if os.environ.get("C4ENG_BATCH", "0") == "1" and all(L < 14 for _, L in rows):
            out.append(f"{o}theorem r_{lname} : {lname}.all (fun e => okE [] (pr {T} e.1) e) = true := by decide +kernel\n")
            out.append(f"lemma i{lname[-1]} : ∀ e ∈ {lname}, Imp [] e.1 e.2 := okAll (T := {T}) r_{lname} {hT}\n")
            return
        terms = [entry(f"{lname}_{k}", Z, L, T, hT, L >= min(14, N - heavy),
                       max(4, P // 2) if L >= 16 else (2 if L == 15 else 1))
                 for k, (Z, L) in enumerate(rows)]
        body = "fa_nil"
        for tm in reversed(terms): body = f"(fa_cons ({tm}) {body})"
        out.append(f"lemma i{lname[-1]} : ∀ e ∈ {lname}, Imp [] e.1 e.2 := by\n  unfold {lname}; exact {body}\n")
    lst("rt3", d["rt3"], "[]", "fa_nil")
    lst("rt2", d["rt2"], "rt3", "i3")
    lst("rt1", d["rt1"], "(rt2 ++ rt3)", "(apI i2 i3)")
    out.append("lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3\n")
    root = entry("top", 0, N, "rt", "ir", True, P)
    out.append(f"lemma iroot : Imp [] 0 {N} := {root}\n")
    return "".join(out).rstrip("\n")

def select_low64(E, name):
    """Select 64 minimum-Hamming-weight edge-hitting positive inputs tailored to graph E
    (maximizes early Al conflict pruning in Sol/Live search compared to static random rows)."""
    f = lambda x: any((x >> a & 1) and (x >> b & 1) for a, b in E)
    if os.environ.get("C4ENG_MINWT", "0") != "1":
        low = [x for x in LOW64 if f(x)]
        rng = random.Random(name)
        while len(low) < 64:
            x = rng.randrange(1024)
            if f(x) and x not in low: low.append(x)
        return low[:64]
    # Priority: weight-2 exact edges first, then weight-3 positives covering diverse edges, then LOW64 fallback
    cands = sorted([x for x in range(1024) if f(x)], key=lambda x: (x.bit_count(), x))
    low = []
    seen = set()
    for x in cands:
        if x.bit_count() <= 2:
            low.append(x); seen.add(x)
    rng = random.Random(name)
    w3 = [x for x in cands if x.bit_count() == 3 and x not in seen]
    rng.shuffle(w3)
    for x in w3:
        if len(low) >= 64: break
        low.append(x); seen.add(x)
    for x in LOW64:
        if len(low) >= 64: break
        if f(x) and x not in seen:
            low.append(x); seen.add(x)
    for x in cands:
        if len(low) >= 64: break
        if x not in seen:
            low.append(x); seen.add(x)
    return low[:64]

def emit(row, out):
    st = " ".join(row["statement"].split()); name = row["module"].rsplit(".", 1)[-1]
    m = re.fullmatch(r"∀ t : ℕ, PEqualNP\.MetaComplexity\.HasCircuitSize 10 \(fun x : Fin 10 → Bool => (.*)\) t → (\d+) ≤ t", st)
    if not m: print("SKIP statement shape"); sys.exit(2)
    body, N = m.group(1), int(m.group(2))
    E = [tuple(map(int, p)) for p in re.findall(r"\(x (\d) && x (\d)\)", body)]
    if " || ".join(f"(x {a} && x {b})" for a, b in E) != body: print("SKIP body shape"); sys.exit(2)
    if N != len(E) + vc(E) - 1: print("SKIP N != |E|+vc-1"); sys.exit(3)
    if N > int(os.environ.get("C4ENG_MAXN", "16")):
        print(f"SKIP N={N} above C4ENG_MAXN"); sys.exit(4)
    low = select_low64(E, name)
    d = build(E, low)
    nats = [d["AA"], d["HX"], d["HY"]] + d["raw"] + [d["TG"]]
    ef = f"(rawP.getD {E[0][0]} 0 &&& rawP.getD {E[0][1]} 0)"
    for a, b in E[1:]: ef = f"({ef} ||| (rawP.getD {a} 0 &&& rawP.getD {b} 0))"
    t = open(TPL).read()
    default_p = "16" if N >= 18 else ("12" if N == 17 else "8")
    if os.environ.get("C4ENG_SPLIT", "0") == "1":   # opt-in: N=18 ph=1 slices still >13.5 GB (workstreams/c4eng_split/FINDINGS.md)
        a = t.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem r3 :")
        b = t.index("@@ROOT@@") + len("@@ROOT@@")
        t = t[:a] + checks(d, N, int(os.environ.get("C4ENG_P", default_p)), int(os.environ.get("C4ENG_HEAVY", "3"))) + t[b:]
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
