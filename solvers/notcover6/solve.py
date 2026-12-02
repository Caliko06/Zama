#!/usr/bin/env python3
"""notcovergen.py <row.json> <out_dir>: "Six-bit table with low word L and high word H is not the union of at most K
possibly overlapping axis-aligned subcubes" (L-lib-notcover6 refute family). Lower bound by pigeonhole: K+1
points of the table, pairwise with a point outside the table inside their spanning subcube, so no cube of a cover
holds two of them. Emits the proof with explicit points and witnesses (`decide +kernel`). Prints `OK <path> k=0`.
Units without such a clique (max clique = K < min cover) are skipped."""
import json, math, os, re, sys


def lp_dual_weights(T, K):
    """Find integer weights w[0..63] >= 0 and M >= 1 such that:
    - w[x] = 0 whenever x not in T
    - sum_{x in c} w[x] <= M for every valid subcube c subseteq T
    - sum_x w[x] >= K * M + 1
    Returns (M, weights) or None."""
    try:
        import z3
    except ImportError:
        return None
    ones = [x for x in range(64) if (T >> x) & 1]
    valid = set()
    for c in range(729):
        dig = [(c // (3 ** i)) % 3 for i in range(6)]
        mask = 0
        for x in range(64):
            if all(dig[i] == 2 or ((x >> i) & 1) == dig[i] for i in range(6)):
                mask |= 1 << x
        if mask and (mask & ~T) == 0:
            valid.add(mask)
    primes = [m1 for m1 in valid if not any(m2 != m1 and (m1 & m2) == m1 for m2 in valid)]
    opt = z3.Optimize()
    W = {x: z3.Real(f"w_{x}") for x in ones}
    for x in ones:
        opt.add(W[x] >= 0)
    for p in primes:
        opt.add(z3.Sum([W[x] for x in ones if (p >> x) & 1]) <= 1)
    obj = z3.Sum([W[x] for x in ones])
    opt.maximize(obj)
    if opt.check() != z3.sat:
        return None
    mod = opt.model()
    val = mod.eval(obj).as_fraction()
    if val <= K:
        return None
    M = 1
    for x in ones:
        M = math.lcm(M, mod.eval(W[x]).as_fraction().denominator)
    weights = [0] * 64
    for x in ones:
        weights[x] = int(mod.eval(W[x]).as_fraction() * M)
    if sum(weights) < K * M + 1:
        return None
    return M, weights


def emit_lp_dual(name, imports, st, wexpr, K, M, weights):
    arms = "\n".join(f"  | {i} => {weights[i]}" for i in range(64) if weights[i] != 0)
    return f"""{imports}

namespace {name}_aux

private def wNat : Nat → Nat
{arms}
  | _ => 0

private def idxToVec (n : Fin 64) : Fin 6 → Bool :=
  fun i => Nat.testBit n.1 i.1

private def inCubeB (c : Fin 6 → Fin 3) (n : Fin 64) : Bool :=
  (List.finRange 6).all fun i => decide (c i = (2 : Fin 3) ∨ c i = (if idxToVec n i then 1 else 0))

private lemma inCubeB_eq_true (c : Fin 6 → Fin 3) (n : Fin 64) :
    inCubeB c n = true ↔ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if idxToVec n i then 1 else 0) := by
  simp [inCubeB, List.all_eq_true, List.mem_finRange]

private lemma code_idxToVec (n : Fin 64) :
    (∑ i : Fin 6, if idxToVec n i then 2 ^ (i : Nat) else 0) = n.1 := by
  revert n; decide +kernel

private lemma wNat_pos_imp_tbl (n : Fin 64) :
    wNat n.1 > 0 → Nat.testBit {wexpr} n.1 = true := by
  revert n; decide +kernel

private lemma total_weight : {K * M + 1} ≤ ∑ n : Fin 64, wNat n.1 := by
  decide +kernel

private lemma cube_bound_fast :
    ∀ c : Fin 6 → Fin 3,
      (∀ n : Fin 64, inCubeB c n = true → Nat.testBit {wexpr} n.1 = true) →
      (∑ n : Fin 64, if inCubeB c n = true then wNat n.1 else 0) ≤ {M} := by
  decide +kernel

theorem refute_main : ({st}) := by
  intro h
  dsimp only at h
  rcases h with ⟨cover, hcard, hcov⟩
  have h1 : ∑ n : Fin 64, wNat n.1 ≤
      ∑ n : Fin 64, ∑ c ∈ cover, (if inCubeB c n = true then wNat n.1 else 0) := by
    apply Finset.sum_le_sum
    intro n _
    by_cases hw : wNat n.1 = 0
    · simp [hw]
    · have hpos : wNat n.1 > 0 := Nat.pos_of_ne_zero hw
      have htb : Nat.testBit {wexpr} n.1 = true := wNat_pos_imp_tbl n hpos
      have htb' : Nat.testBit {wexpr} (∑ i : Fin 6, if idxToVec n i then 2 ^ (i : Nat) else 0) = true := by
        rw [code_idxToVec n]; exact htb
      obtain ⟨c, hc, hcx⟩ := (hcov (idxToVec n)).1 htb'
      have hcb : inCubeB c n = true := (inCubeB_eq_true c n).2 hcx
      calc wNat n.1
          = (if inCubeB c n = true then wNat n.1 else 0) := by simp [hcb]
        _ ≤ ∑ c' ∈ cover, (if inCubeB c' n = true then wNat n.1 else 0) :=
            Finset.single_le_sum (f := fun c' => if inCubeB c' n = true then wNat n.1 else 0)
              (fun _ _ => Nat.zero_le _) hc
  rw [Finset.sum_comm] at h1
  have h2 : ∑ c ∈ cover, ∑ n : Fin 64, (if inCubeB c n = true then wNat n.1 else 0) ≤
      ∑ c ∈ cover, {M} := by
    apply Finset.sum_le_sum
    intro c hc
    apply cube_bound_fast c
    intro n hin
    have hcx := (inCubeB_eq_true c n).1 hin
    have htb' := (hcov (idxToVec n)).2 ⟨c, hc, hcx⟩
    rw [code_idxToVec n] at htb'
    exact htb'
  simp only [Finset.sum_const, smul_eq_mul] at h2
  have h3 : cover.card * {M} ≤ {K} * {M} := Nat.mul_le_mul_right {M} hcard
  have h4 := total_weight
  omega

end {name}_aux

theorem {name} : ({st}) :=
  {name}_aux.refute_main
"""

def join_out(T, a, b):  # a point of the subcube spanned by a, b that is outside T, else None
    s = a ^ b
    base = a & (63 & ~s)
    x = s
    while True:
        if not (T >> (base | x)) & 1:
            return base | x
        if x == 0:
            return None
        x = (x - 1) & s


def clique(T, need):
    P = [x for x in range(64) if (T >> x) & 1]
    adj = {a: {b for b in P if b != a and join_out(T, a, b) is not None} for a in P}
    best = []

    def go(R, C):
        nonlocal best
        if len(R) > len(best):
            best = list(R)
        if len(best) >= need:
            return True
        if len(R) + len(C) <= len(best):
            return False
        for v in sorted(C, key=lambda v: -len(adj[v] & C)):
            if go(R + [v], C & adj[v]):
                return True
            C = C - {v}
            if len(R) + len(C) <= len(best):
                return False
        return False

    go([], set(P))
    return best[:need] if len(best) >= need else None


def main():
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        uid = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next(g for g in row["gaps"] if uid is None or g["id"] == uid[1])
    st = row["statement"].strip()
    if not st.startswith("¬"):
        sys.exit("SKIP: not the refute twin")
    mw = re.search(r"Nat\.testBit (\(\((\d+) : Nat\) \+ \((\d+) : Nat\) \* 4294967296\)) \(code x\)", st)
    mk = re.search(r"cover\.card ≤ (\d+)", st)
    if not (mw and mk):
        sys.exit("SKIP: statement shape")
    wexpr, lo, hi, K = mw[1], int(mw[2]), int(mw[3]), int(mk[1])
    T = (lo + hi * 4294967296) & ((1 << 64) - 1)
    n = K + 1
    name = row.get("module") or ("PEqualNP.Outside." + row["id"].replace("-", "_"))
    imports = "\n".join(f"import {i}" for i in row.get("imports", ["PEqualNP.Defs"]))
    pts = clique(T, n)
    if pts is None:
        lp = lp_dual_weights(T, K)
        if lp is None:
            sys.exit(f"SKIP: no clique of {n} and LP <= {K}")
        M, weights = lp
        src = emit_lp_dual(name, imports, st, wexpr, K, M, weights)
        os.makedirs(out, exist_ok=True)
        path = os.path.join(out, os.path.basename(row.get("file") or (row["id"].replace("-", "_") + ".lean")))
        open(path, "w").write(src)
        print(f"OK {path} k=0 lp_M={M}")
        return
    q = []
    for a in pts:
        for b in pts:
            w = 0 if a == b else join_out(T, a, b)
            assert w is not None and (a == b or not (T >> w) & 1)
            q.append(w)
    assert all((T >> p) & 1 for p in pts)
    code = "∑ i : Fin 6, if {v} then 2 ^ (i : Nat) else 0"
    pl = "[" + ", ".join(map(str, pts)) + "]"
    ql = "[" + ", ".join(map(str, q)) + "]"
    src = f"""{imports}

theorem {name} : ({st}) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit {wexpr} ({code.format(v="P j i")}) = true) →
      (∀ j k, j ≠ k → Nat.testBit {wexpr} ({code.format(v="Q j k i")}) = false ∧
        ∀ i, P j i = P k i → Q j k i = P j i) →
      n ≤ cover.card := by
    intro n P Q hP hQ
    have hin : ∀ j, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if P j i then 1 else 0) :=
      fun j => (h (P j)).1 (hP j)
    choose f hf hfx using hin
    have hinj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      obtain ⟨hQf, hQa⟩ := hQ j k hne
      have hT : Nat.testBit {wexpr} ({code.format(v="Q j k i")}) = true := by
        refine (h (Q j k)).2 ⟨f j, hf j, fun i => ?_⟩
        have e1 := hfx j i
        have e2 := hfx k i
        rw [← hjk] at e2
        by_cases hpq : P j i = P k i
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · right
            rw [hQa i hpq]
            exact e1
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · rcases e2 with e2 | e2
            · exact Or.inl e2
            · exfalso
              rw [e1] at e2
              revert hpq e2
              generalize P j i = a
              generalize P k i = b
              cases a <;> cases b <;> decide
      rw [hQf] at hT
      exact Bool.false_ne_true hT
    have hg : Function.Injective (fun j => (⟨f j, hf j⟩ : cover)) :=
      fun j k e => hinj (congrArg Subtype.val e)
    have hle := Fintype.card_le_of_injective _ hg
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  have hn := key {n} (fun j i => Nat.testBit (({pl} : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (({ql} : List Nat).getD (j.val * {n} + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
"""
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, os.path.basename(row.get("file") or (row["id"].replace("-", "_") + ".lean")))
    open(path, "w").write(src)
    print(f"OK {path} k=0 clique={n}")


if __name__ == "__main__":
    main()
