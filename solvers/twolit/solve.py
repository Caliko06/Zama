"""ROW.json OUTDIR -> L_meta_<N>.lean, two-lit function refute family (pequalnp family).
Uses live-wire-set search certificate (from templates/onerow_live.lean, koolkao Apache-2.0).
Prints 'OK <path> k=0'."""
import sys, os, re, json

HERE = os.path.dirname(os.path.abspath(__file__))

def lit(x):
    limbs = []
    while True:
        limbs.append(x & ((1 << 64) - 1))
        x >>= 64
        if not x:
            break
    e = hex(limbs[-1])
    for l in reversed(limbs[:-1]):
        e = f"Nat.lor (Nat.shiftLeft ({e}) 64) {hex(l)}"
    return e

def main():
    row = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    if "gaps" in row:
        m_uid = re.search(r"(L-meta-\d+)", os.path.basename(sys.argv[1]))
        if m_uid:
            uid_s = m_uid[1]
            row = next(g for g in row["gaps"] if g["id"] == uid_s)
        else:
            row = row["gaps"][0]

    title = row["title"]
    stmt = row["statement"]
    assert title.startswith("It is false that: The two-lit function of the graph H on "), f"other family: {title}"

    n = int(re.search(r"on (\d+) points", title)[1])
    mask = int(re.search(r"mask (\d+)", title)[1])
    k = int(re.search(r"at most (\d+) gates", title)[1])
    uid = row["id"].replace("-", "_")

    # All (i, j) with 0 <= i <= j < n (the 21 unordered pairs for n = 6)
    pts = [(i, j) for i in range(n) for j in range(i, n)]
    on = [p for p in pts if (mask >> (n * p[0] + p[1])) & 1]
    off = [p for p in pts if p not in on]
    if not on or not off:
        sys.exit("SKIP: constant two-lit function")

    pairs = [(a, b) for a in on for b in off]
    # Hardest pairs (sharing a coordinate / closest Hamming distance) first for faster ncuts pruning
    def pair_dist(q):
        (a1, a2), (b1, b2) = q
        sa = {a1, a2}
        sb = {b1, b2}
        return len(sa ^ sb)
    pairs.sort(key=pair_dist)

    P = len(pairs)
    rows = [q[0] for q in pairs] + [q[1] for q in pairs]
    M = (1 << P) - 1
    M2 = (1 << (2 * P)) - 1

    raw_inp = [
        sum(1 << idx for idx, (a, b) in enumerate(rows) if (a == i or b == i))
        for i in range(n)
    ]
    inp = sorted(set(x for x in raw_inp if x not in (0, M2)))

    big = [M, 1 << P, M2, M2 ^ M] + inp
    bn = "\n".join(f"def bigNat_{i} : Nat := {lit(v)}" for i, v in enumerate(big))
    inp_list = "[" + ", ".join(f"bigNat_{4 + i}" for i in range(len(inp))) + "]"
    rows_list = "[" + ", ".join(f"({a}, {b})" for a, b in rows) + "]"

    tpl = open(os.path.join(HERE, "onerow_live.lean")).read()
    # Keep everything up through "end CircP"
    marker = "\nend CircP\n"
    idx = tpl.index(marker)
    head = tpl[: idx + len(marker)]

    # Adapt 5x5 oneRow (10 inputs) -> n-point twoLit (n inputs)
    repls = [
        (
            "def rows2P : List (Fin 5 × Fin 5) := __ROWS__\n"
            "def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2",
            f"def rows2P : List (Fin {n} × Fin {n}) := __ROWS__\n"
            f"def oneRow (p : Fin {n} × Fin {n}) : List Bool := List.ofFn fun k : Fin {n} => decide (k = p.1 ∨ k = p.2)",
        ),
        (
            "lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel",
            f"lemma hX2P_wlen : ∀ w ∈ X2P, w.length = {n} := by decide +kernel",
        ),
        (
            "lemma hINP2P_cov : (List.range 10).all (fun i =>",
            f"lemma hINP2P_cov : (List.range {n}).all (fun i =>",
        ),
        (
            "lemma hGOAL_eq : enc (rows2P.map (fun p => (__T__ : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel",
            f"lemma hGOAL_eq : enc (rows2P.map (fun p => (__T__ : ℕ).testBit ({n} * min p.1.val p.2.val + max p.1.val p.2.val))) = M60 := by decide +kernel",
        ),
        (
            "(hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (__T__ : ℕ).testBit (5 * u.val + v.val)) C) : False := by",
            f"(hrep : ∀ i j : Fin {n}, C.eval (List.ofFn fun k : Fin {n} => decide (k = i ∨ k = j)) = (__T__ : ℕ).testBit ({n} * min i.val j.val + max i.val j.val)) : False := by",
        ),
        (
            "intro i; by_cases h : i < 10",
            f"intro i; by_cases h : i < {n}",
        ),
        (
            "have hb := build_mono (to_buildP C.gates hF 10 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs",
            f"have hb := build_mono (to_buildP C.gates hF {n} X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs",
        ),
    ]
    for old, new in repls:
        assert old in head, f"missing template anchor: {old[:60]}"
        head = head.replace(old, new, 1)

    chunks = (
        "set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in\n"
        f"lemma roots_ok : ROOTS.all (fun l => !nopt {k} l) = true := by decide +kernel\n"
    )

    for a, b in [
        ("__BIGNATS__", bn),
        ("__P__", str(P)),
        ("__ROWS__", rows_list),
        ("__INP__", inp_list),
        ("__CHUNKS__", chunks),
        ("__T__", str(mask)),
        ("__K1__", str(k)),
        ("__UID__", uid),
    ]:
        head = head.replace(a, b)

    tail = f"""
end PEqualNP.Outside.{uid}

theorem PEqualNP.Outside.{uid} :
    {stmt} := by
  rintro ⟨C, hC, hs, hrep⟩
  exact PEqualNP.Outside.{uid}.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.{uid}.NT]⟩) hs hrep
"""

    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, f"{uid}.lean")
    with open(path, "w") as f:
        f.write(head + tail)
    print(f"OK {path} k=0")

if __name__ == "__main__":
    main()
