"""ROW.json OUTDIR -> V_meta_<N>__k<k>.lean, 6x6 monotone one-active-row-and-column value family.
Uses homomorphic projection (6x6 -> RxC, dropping d forced inputs) via sol/ra/minc6p + BST DAG
certificate on the small projected BitVec (2*P_sub) space.
Prints 'OK <path> k=<k>'."""
import sys, os, re, json, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))

def build_bst(vals):
    if not vals:
        return ".e"
    m = len(vals) // 2
    return f"(.n {hex(vals[m])} {build_bst(vals[:m])} {build_bst(vals[m+1:])})"

def build_chunked_bst(name, vals, chunk_size=85):
    if len(vals) <= chunk_size + 20:
        return f"private def {name} : BST :=\n  {build_bst(vals)}\n", []
    chunks, pivots = [], []
    i, n = 0, len(vals)
    while i < n:
        end = min(i + chunk_size, n)
        if n - end < 20:
            end = n
        chunks.append(vals[i:end])
        if end < n:
            pivots.append(vals[end])
            i = end + 1
        else:
            break
    defs, cnames = [], []
    for idx, ch in enumerate(chunks):
        cn = f"{name}_c{idx}"
        cnames.append(cn)
        defs.append(f"private def {cn} : BST :=\n  {build_bst(ch)}\n")
    def outer(lo, hi):
        if lo == hi:
            return cnames[lo]
        m = (lo + hi) // 2
        return f"(.n {hex(pivots[m])} {outer(lo, m)} {outer(m+1, hi)})"
    defs.append(f"private def {name} : BST :=\n  {outer(0, len(chunks)-1)}\n")
    return "".join(defs), cnames

def build_warr(depth, items):
    if depth == 0:
        v = items[0] if items else 0
        return f"(.l {hex(v)})"
    return f"(.b {build_warr(depth - 1, items[0::2])} {build_warr(depth - 1, items[1::2])})"

def build_idbst(pairs):
    if not pairs:
        return ".e"
    m = len(pairs) // 2
    w, wid = pairs[m]
    return f"(.n {hex(w)} {wid} {build_idbst(pairs[:m])} {build_idbst(pairs[m+1:])})"

def encode_ids(ids, B):
    c = 0
    for x in reversed(ids):
        c = (x + 1) + B * c
    return c

def main():
    row = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    if "gaps" in row:
        uid_m = re.search(r"(L-meta-\d+)", os.path.basename(sys.argv[1]))[1]
        row = next(g for g in row["gaps"] if g["id"] == uid_m)
    N = int(re.search(r"(\d+)$", row["id"])[1])
    title = row["title"]
    assert title.startswith("Six-by-six table "), f"other family: {title}"
    T = int(re.search(r"table (\d+)", title)[1])
    vmax = int(row.get("value_max") or 18)

    max_dead = int(os.environ.get("SIX_MAXDEAD", "25000"))
    minc_t = os.environ.get("MINC6P_T", "20")

    r = subprocess.run(
        [os.path.join(HERE, "ra", "minc6p"), str(T), str(vmax), minc_t, "--cert", f"--maxdead={max_dead}"],
        capture_output=True, text=True
    )
    if r.returncode != 0:
        print("FAIL minc6p", r.returncode, (r.stdout + r.stderr)[-200:], file=sys.stderr)
        sys.exit(3)

    lines = r.stdout.splitlines()
    assert lines[0].startswith("k "), f"bad output: {lines[:3]}"
    k = int(lines[0].split()[1])
    gates = [lines[1 + i].split() for i in range(k)]
    idx = 1 + k
    pr = lines[idx].split()
    assert pr[0] == "proj"
    rmask, cmask, d = int(pr[1]), int(pr[2]), int(pr[3])
    idx += 1
    drops = []
    for _ in range(d):
        dp = lines[idx].split()
        assert dp[0] == "drop"
        drops.append((int(dp[1]), int(dp[2]), int(dp[3])))
        idx += 1

    assert lines[idx].startswith("wires ")
    nw = int(lines[idx].split()[1])
    idx += 1
    raw_wires = [int(lines[idx + i]) for i in range(nw)]
    idx += nw

    r_max = k - 1 - d
    assert r_max >= 1
    dead_raw = [[] for _ in range(r_max + 1)]
    total_dead = 0
    for lvl in range(r_max + 1):
        parts = lines[idx].split()
        assert parts[0] == "dead" and int(parts[1]) == lvl
        cnt = int(parts[2])
        idx += 1
        total_dead += cnt
        for j in range(cnt):
            dead_raw[lvl].append([int(x) for x in lines[idx + j].split()])
        idx += cnt

    # Verify witness circuit on all 36 inputs
    pts36 = [(u, v) for u in range(6) for v in range(6)]
    in36 = [sum(1 << (6*u + v) for u, v in pts36 if (u == i if i < 6 else v == i - 6)) for i in range(12)]
    vals = list(in36)
    for op, a, b in gates:
        va, vb = vals[int(a)], vals[int(b)]
        vals.append((va & vb) if op == "and" else (va | vb))
    assert vals[-1] == T and len(gates) == k, "witness eval mismatch"

    # Build projected submatrix RxC
    rs = [i for i in range(6) if (rmask >> i) & 1]
    cs = [j for j in range(6) if (cmask >> j) & 1]
    R, C = len(rs), len(cs)
    pos_sub = [] # (sub_bit_idx, bit36_idx)
    neg_sub = []
    for ri, r_orig in enumerate(rs):
        for ci, c_orig in enumerate(cs):
            sb = ri * C + ci
            b36 = 6 * r_orig + c_orig
            if (T >> b36) & 1:
                pos_sub.append((sb, b36))
            else:
                neg_sub.append((sb, b36))
    NP, NN = len(pos_sub), len(neg_sub)
    P = NP * NN
    W2 = 2 * P

    # Expand submatrix wire (R*C bits) to BitVec W2 (low P bits = neg_sub[i%NN], high P bits = pos_sub[(i-P)//NN])
    cell_mask = [0] * (R * C)
    rep_lo = 0
    for p_i in range(NP):
        rep_lo |= 1 << (p_i * NN)
    for n_i, (sb, _) in enumerate(neg_sub):
        cell_mask[sb] |= rep_lo << n_i
    block_nn = (1 << NN) - 1
    for p_i, (sb, _) in enumerate(pos_sub):
        cell_mask[sb] |= block_nn << (P + p_i * NN)

    def expand_sub(wsub):
        res = 0
        m = wsub
        while m:
            lsb = m & -m
            b = lsb.bit_length() - 1
            res |= cell_mask[b]
            m ^= lsb
        return res

    expanded = [expand_sub(w) for w in raw_wires]
    order = sorted(range(nw), key=lambda i: expanded[i])
    sorted_bv = [expanded[i] for i in order]
    assert len(set(sorted_bv)) == nw, "wire collision in BitVec"
    old_to_new = [0] * nw
    for new_id, old_id in enumerate(order):
        old_to_new[old_id] = new_id

    D = 7
    while (1 << D) <= nw:
        D += 1
    B = 1 << D
    FUEL = r_max + 2
    SUB_K = r_max + 1  # = k - d

    # Surviving projected inputs (R rows + C cols) in BitVec W2
    sub_in_rc = [0] * (R + C)
    for ri in range(R):
        for ci in range(C):
            p = ri * C + ci
            sub_in_rc[ri] |= 1 << p
            sub_in_rc[R + ci] |= 1 << p
    raw_inputs_bv = [expand_sub(w) for w in sub_in_rc]

    wire_arr_str = build_warr(D, sorted_bv)
    wire_id_tree_str = build_idbst([(sorted_bv[i], i) for i in range(nw)])

    dead_defs, hvalid_defs = [], []
    for r_lvl in range(r_max + 1):
        codes = sorted(encode_ids(sorted(old_to_new[x] for x in st), B) for st in dead_raw[r_lvl])
        d_str, cnames = build_chunked_bst(f"dead_{r_lvl}", codes, chunk_size=85)
        dead_defs.append(d_str)
        if r_lvl >= 1:
            prev = r_lvl - 1
            if not codes:
                hvalid_defs.append(f"private theorem hvalid_{prev} : allBST (checkState dead_{prev} {prev}) dead_{r_lvl} = true := rfl\n")
            elif not cnames:
                hvalid_defs.append(
                    f"set_option maxRecDepth 8000 in\nset_option maxHeartbeats 4000000 in\n"
                    f"private theorem hvalid_{prev} : allBST (checkState dead_{prev} {prev}) dead_{r_lvl} = true := by\n"
                    f"  decide +kernel\n"
                )
            else:
                for cn in cnames:
                    suffix = cn.split("_")[-1]
                    hvalid_defs.append(
                        f"set_option maxRecDepth 8000 in\nset_option maxHeartbeats 4000000 in\n"
                        f"private theorem hvalid_{prev}_{suffix} : allBST (checkState dead_{prev} {prev}) {cn} = true := by\n"
                        f"  decide +kernel\n"
                    )
                c_refs = ", ".join(f"hvalid_{prev}_{cn.split('_')[-1]}" for cn in cnames)
                hvalid_defs.append(
                    f"set_option maxRecDepth 8000 in\nset_option maxHeartbeats 4000000 in\n"
                    f"private theorem hvalid_{prev} : allBST (checkState dead_{prev} {prev}) dead_{r_lvl} = true := by\n"
                    f"  simp only [dead_{r_lvl}, allBST, {c_refs}, Bool.and_true]\n"
                    f"  decide +kernel\n"
                )

    dead_match = "\n".join(f"  | {i} => dead_{i}" for i in range(r_max + 1)) + "\n  | _ => .e"
    hvalid_match = "\n".join(f"  | {i} => exact hvalid_{i}" for i in range(r_max)) + f"\n  | n + {r_max} => omega"

    uid = f"V_meta_{N}__k{k}"
    pos36_str = "[" + ", ".join(str(b36) for _, b36 in pos_sub) + "]"
    neg36_str = "[" + ", ".join(str(b36) for _, b36 in neg_sub) + "]"
    raw_in_str = "[" + ", ".join(hex(v) for v in raw_inputs_bv) + "]"
    in36_str = "[" + ", ".join(str(v) for v in in36) + "]"

    # Forced input proofs
    drop_defs = []
    drop_need_proofs = []
    drop_list_elems = []
    for idx_d, (in_i, p36, q36) in enumerate(drops):
        dn = f"dropped_{idx_d}"
        drop_list_elems.append(dn)
        drop_defs.append(f"private def {dn} : Wire36 := in36 ⟨{in_i}, by decide⟩\n")
        drop_need_proofs.append(f"""private theorem need_drop_{idx_d} {{s : Finset Wire36}} {{n : ℕ}}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36) : {dn} ∈ s := by
  apply input_forced (p := {p36}) (q := {q36}) b sub (by decide) (by decide)
  have individual : ∀ k : Fin 12, in36 k ≠ {dn} → (in36 k).getLsbD {p36} ≤ (in36 k).getLsbD {q36} := by
    intro k; fin_cases k <;> decide +kernel
  intro w mem diff
  rcases Finset.mem_insert.mp mem with rfl | raw
  · decide
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact individual k diff
""")

    drop_list_str = "[" + ", ".join(drop_list_elems) + "]"
    # Build proof that every element of droppedList is in lost project s
    drop_mem_cases = []
    for idx_d in range(d):
        drop_mem_cases.append(f"  have h{idx_d} : dropped_{idx_d} ∈ lost project s := Finset.mem_filter.mpr ⟨need_drop_{idx_d} use.to_build sub, by decide +kernel⟩")
    drop_mem_str = "\n".join(drop_mem_cases)
    if d == 1:
        sub_proof = "    simp only [droppedList, List.mem_toFinset, List.mem_singleton] at hw\n    subst hw; exact h0"
    else:
        rc_pats = " | ".join(["rfl"] * d)
        branches = "\n".join(f"    · exact h{idx_d}" for idx_d in range(d))
        sub_proof = (
            "    simp only [droppedList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hw\n"
            f"    rcases hw with {rc_pats}\n" + branches
        )

    G = "PEqualNP.CircuitLowerBounds.GateOp."
    gates_str = ", ".join(f"{{ op := {G}{op}, inputs := [{a}, {b}] }}" for op, a, b in gates)
    wit_str = f"({{ gates := [{gates_str}], output := {12 + k - 1} }} : PEqualNP.CircuitLowerBounds.Circuit)"

    lean = f"""import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.{uid}_aux

section Live

variable {{α : Type}} [DecidableEq α]

private def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

private def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {{goal}}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

private theorem build_more_inputs (ops : α → α → Finset α) (goal : α) (fuel : ℕ)
    {{t s : Finset α}} (within : t ⊆ s) (h : build ops goal fuel t) :
    build ops goal fuel s := by
  induction fuel generalizing t s with
  | zero => exact within h
  | succ fuel ih =>
    rcases h with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
    · exact Or.inl (ih within fewer)
    · refine Or.inr ⟨a, within a_mem, b, within b_mem, different, z, valid, ?_⟩
      exact ih (Finset.insert_subset_insert _ within) next

private theorem build_more_fuel (ops : α → α → Finset α) (goal : α) (available : Finset α)
    {{fuel limit : ℕ}} (bound : fuel ≤ limit) (h : build ops goal fuel available) :
    build ops goal limit available := by
  induction limit with
  | zero =>
    have eq : fuel = 0 := by omega
    rwa [← eq]
  | succ limit ih =>
    by_cases last : fuel = limit + 1
    · rwa [← last]
    · exact Or.inl (ih (by omega))

private theorem build_mono_ops {{ops1 ops2 : α → α → Finset α}} {{goal : α}} {{k : ℕ}} {{s : Finset α}}
    (hsub : ∀ a b, ops1 a b ⊆ ops2 a b) (h : build ops1 goal k s) : build ops2 goal k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr ⟨a, ha, b, hb, hab, z, hsub a b hz, ih tail⟩

private def predecessor (after : Finset α) (a b z : α) : Finset α :=
  insert a (insert b (after.erase z))

private def Used (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, before => before = {{goal}}
  | n + 1, before => ∃ (after : Finset α) (a b z : α),
      a ≠ b ∧ z ≠ a ∧ z ≠ b ∧ z ∈ ops a b ∧ z ∈ after ∧
      Used ops goal n after ∧ before = predecessor after a b z

private theorem Used.to_build {{ops : α → α → Finset α}} {{goal : α}} {{n : ℕ}} {{s : Finset α}}
    (used : Used ops goal n s) : build ops goal n s := by
  induction n generalizing s with
  | zero => change s = {{goal}} at used; subst s; exact Finset.mem_singleton_self goal
  | succ n ih =>
    obtain ⟨after, a, b, z, different, newA, newB, valid, consumed, rest, rfl⟩ := used
    refine Or.inr ⟨a, by simp [predecessor], b, by simp [predecessor], different, z, valid, ?_⟩
    apply build_more_inputs ops goal n _ (ih rest)
    intro w hw
    by_cases new : w = z
    · subst w; exact Finset.mem_insert_self _ _
    · simp [predecessor, Finset.mem_insert, Finset.mem_erase, new, hw]

private theorem extract_used (ops : α → α → Finset α) (goal : α) (fuel : ℕ)
    (available : Finset α) (derived : build ops goal fuel available) :
    ∃ n ≤ fuel, ∃ inputs ⊆ available, Used ops goal n inputs := by
  induction fuel generalizing available with
  | zero => exact ⟨0, Nat.le_refl _, {{goal}}, Finset.singleton_subset_iff.mpr derived, rfl⟩
  | succ fuel ih =>
    rcases derived with fewer | ⟨a, a_mem, b, b_mem, different, z, valid, next⟩
    · obtain ⟨n, hn, inputs, included, used⟩ := ih available fewer
      exact ⟨n, by omega, inputs, included, used⟩
    · obtain ⟨n, hn, inputs, included, used⟩ := ih (insert z available) next
      by_cases needsZ : z ∈ inputs ∧ z ∉ available
      · rcases needsZ with ⟨consumed, fresh⟩
        refine ⟨n + 1, by omega, predecessor inputs a b z, ?_,
          ⟨inputs, a, b, z, different, fun h => fresh (h.symm ▸ a_mem),
            fun h => fresh (h.symm ▸ b_mem), valid, consumed, used, rfl⟩⟩
        intro w hw
        simp only [predecessor, Finset.mem_insert, Finset.mem_erase] at hw
        rcases hw with rfl | rfl | ⟨neq, mem⟩
        · exact a_mem
        · exact b_mem
        · exact (Finset.mem_insert.mp (included mem)).resolve_left neq
      · refine ⟨n, by omega, inputs, ?_, used⟩
        intro w hw
        rcases Finset.mem_insert.mp (included hw) with rfl | old
        · exact Classical.byContradiction fun fresh => needsZ ⟨hw, fresh⟩
        · exact old

private theorem compress {{ops : α → α → Finset α}} {{goal : α}} {{k : ℕ}} {{available : Finset α}}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero => exact ⟨{{goal}}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

private theorem live_card {{ops : α → α → Finset α}} {{goal : α}} {{k : ℕ}} {{s : Finset α}}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {{goal}} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

private theorem live_separates {{ops : α → α → Finset α}} {{goal : α}} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {{k : ℕ}} {{s : Finset α}} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {{goal}} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

private theorem first_live {{ops : α → α → Finset α}} {{goal : α}} {{k : ℕ}} {{s : Finset α}}
    (h : live ops goal (k + 1) s) :
    s = {{goal}} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

-- Homomorphic projection from BitVec 36 to projected BitVec (2*P_sub)
section Projection

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private abbrev Wire36 := BitVec 36
private def goodOps {{n : ℕ}} (a b : BitVec n) : Finset (BitVec n) :=
  ({{a &&& b, a ||| b}} : Finset (BitVec n)).filter (fun z => z ≠ 0 ∧ z ≠ BitVec.allOnes n)
private abbrev ops36 (a b : Wire36) : Finset Wire36 := goodOps a b

private def in36 (k : Fin 12) : Wire36 :=
  ({in36_str} : List Wire36).getD k.val 0
private def initial36 : Finset Wire36 := insert 0 (Finset.univ.image in36)

private def gateValue {{ι : Type*}} (g : Gate) (wires : ι → List Bool) : ι → Bool := fun i =>
  g.op.eval (g.inputs.map fun j => (wires i).getD j false)
private def advance {{ι : Type*}} (g : Gate) (wires : ι → List Bool) (i : ι) : List Bool :=
  wires i ++ [gateValue g wires i]
private def Supported (g : Gate) : Prop :=
  g.op ∈ ({{GateOp.and, GateOp.or}} : Set GateOp) ∧ g.inputs.length ≤ 2
private abbrev full36 : Wire36 := BitVec.allOnes 36
private def Available (wires : Finset Wire36) (word : Wire36) : Prop :=
  word = full36 ∨ word ∈ wires
private def Covers (available : Finset Wire36) (wires : Fin 36 → List Bool) : Prop :=
  ∀ j, ∃ word, Available available word ∧ ∀ r : Fin 36, word.getLsbD r.val = (wires r).getD j false
private def Step (before after : Finset Wire36) : Prop :=
  after = before ∨ ∃ a ∈ before, ∃ b ∈ before, a ≠ b ∧ ∃ z ∈ ops36 a b, after = insert z before

private theorem step_subset {{before after : Finset Wire36}} (step : Step before after) : before ⊆ after := by
  rcases step with rfl | ⟨_, _, _, _, _, z, _, rfl⟩
  · exact Finset.Subset.rfl
  · exact Finset.subset_insert z before

private theorem step_build {{before after : Finset Wire36}} (step : Step before after)
    (g : Wire36) (n : ℕ) (w : build ops36 g n after) : build ops36 g (n + 1) before := by
  rcases step with rfl | ⟨a, aMem, b, bMem, distinct, z, hz, rfl⟩
  · exact Or.inl w
  · exact Or.inr ⟨a, aMem, b, bMem, distinct, z, hz, w⟩

private theorem emit_same {{available : Finset Wire36}} {{z : Wire36}} (h : Available available z) :
    ∃ after, Step available after ∧ Available after z := ⟨available, Or.inl rfl, h⟩
private theorem emit_zero {{available : Finset Wire36}} (anchor : 0 ∈ available) :
    ∃ after, Step available after ∧ Available after 0 := emit_same (Or.inr anchor)
private theorem emit_full (available : Finset Wire36) :
    ∃ after, Step available after ∧ Available after full36 := emit_same (Or.inl rfl)

private theorem emit_regular {{available : Finset Wire36}} (anchor : 0 ∈ available)
    {{a b z : Wire36}} (ha : a ∈ available) (hb : b ∈ available) (distinct : a ≠ b)
    (generated : z ≠ 0 → z ≠ full36 → z ∈ ops36 a b) :
    ∃ after, Step available after ∧ Available after z := by
  by_cases zero : z = 0
  · subst z; exact emit_zero anchor
  by_cases one : z = full36
  · subst z; exact emit_full available
  by_cases already : z ∈ available
  · exact emit_same (Or.inr already)
  exact ⟨insert z available, Or.inr ⟨a, ha, b, hb, distinct, z, generated zero one, rfl⟩,
    Or.inr (Finset.mem_insert_self _ _)⟩

private theorem emit_and {{available : Finset Wire36}} (anchor : 0 ∈ available)
    {{a b : Wire36}} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a &&& b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_and] using emit_same hb
  rcases hb with rfl | hb
  · simpa only [BitVec.and_allOnes] using emit_same (Or.inr ha)
  by_cases equal : a = b
  · subst b; simpa only [BitVec.and_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a; rw [show (0 : Wire36) &&& b = 0 from BitVec.zero_and]; exact emit_zero anchor
  by_cases bz : b = 0
  · subst b; rw [show a &&& (0 : Wire36) = 0 from BitVec.and_zero]; exact emit_zero anchor
  apply emit_regular anchor ha hb equal
  intro nz nf; unfold ops36 goodOps; exact Finset.mem_filter.mpr ⟨by simp, nz, nf⟩

private theorem emit_or {{available : Finset Wire36}} (anchor : 0 ∈ available)
    {{a b : Wire36}} (ha : Available available a) (hb : Available available b) :
    ∃ after, Step available after ∧ Available after (a ||| b) := by
  rcases ha with rfl | ha
  · simpa only [BitVec.allOnes_or] using emit_full available
  rcases hb with rfl | hb
  · simpa only [BitVec.or_allOnes] using emit_full available
  by_cases equal : a = b
  · subst b; simpa only [BitVec.or_self] using emit_same (Or.inr ha)
  by_cases az : a = 0
  · subst a; rw [show (0 : Wire36) ||| b = b from BitVec.zero_or]; exact emit_same (Or.inr hb)
  by_cases bz : b = 0
  · subst b; rw [show a ||| (0 : Wire36) = a from BitVec.or_zero]; exact emit_same (Or.inr ha)
  apply emit_regular anchor ha hb equal
  intro nz nf; unfold ops36 goodOps; exact Finset.mem_filter.mpr ⟨by simp, nz, nf⟩

private theorem emit_gate (g : Gate) (supported : Supported g)
    (available : Finset Wire36) (anchor : 0 ∈ available)
    (wires : Fin 36 → List Bool) (covers : Covers available wires) :
    ∃ after word, Step available after ∧ Available after word ∧
      ∀ r : Fin 36, word.getLsbD r.val = gateValue g wires r := by
  rcases g with ⟨op, inputs⟩
  rcases supported with ⟨ops, arity⟩
  change inputs.length ≤ 2 at arity
  have falseWord : ∀ r : Fin 36, (0 : Wire36).getLsbD r.val = false := by simp
  have trueWord : ∀ r : Fin 36, full36.getLsbD r.val = true := by intro r; simp [r.isLt]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops
  rcases ops with rfl | rfl
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, full36, Or.inl rfl, Or.inl rfl, trueWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_and anchor hu hv
      exact ⟨after, u &&& v, step, adm, by intro r; rw [BitVec.getLsbD_and, vu r, vv r]; simp [gateValue, GateOp.eval]⟩
    · simp at arity
  · rcases inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · exact ⟨available, 0, Or.inl rfl, Or.inr anchor, falseWord⟩
    · obtain ⟨u, hu, val⟩ := covers a
      exact ⟨available, u, Or.inl rfl, hu, by simpa [gateValue, GateOp.eval] using val⟩
    · obtain ⟨u, hu, vu⟩ := covers a
      obtain ⟨v, hv, vv⟩ := covers b
      obtain ⟨after, step, adm⟩ := emit_or anchor hu hv
      exact ⟨after, u ||| v, step, adm, by intro r; rw [BitVec.getLsbD_or, vu r, vv r]; simp [gateValue, GateOp.eval]⟩
    · simp at arity

private theorem advance_covers (g : Gate) (available after : Finset Wire36)
    (wires : Fin 36 → List Bool) (size : ℕ) (lengths : ∀ i, (wires i).length = size)
    (covers : Covers available wires) (sub : available ⊆ after) (anchor : 0 ∈ after)
    (word : Wire36) (adm : Available after word)
    (value : ∀ r : Fin 36, word.getLsbD r.val = gateValue g wires r) :
    Covers after (advance g wires) := by
  intro j
  by_cases earlier : j < size
  · obtain ⟨w, hw, vw⟩ := covers j
    refine ⟨w, hw.imp_right (fun member => sub member), ?_⟩
    intro r; rw [vw r]; simp [advance, List.getD_eq_getElem?_getD, List.getElem?_append, lengths, earlier]
  · by_cases current : j = size
    · subst j; refine ⟨word, adm, ?_⟩
      intro r; rw [value r]; simp [advance, List.getD_eq_getElem?_getD, lengths]
    · refine ⟨0, Or.inr anchor, ?_⟩
      intro r
      have out : (advance g wires r).length ≤ j := by simp [advance, lengths]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none out]

private theorem fold36 (gates : List Gate) (supported : ∀ g ∈ gates, Supported g)
    (available : Finset Wire36) (anchor : 0 ∈ available) (wires : Fin 36 → List Bool)
    (size : ℕ) (lengths : ∀ r, (wires r).length = size) (covers : Covers available wires)
    (output : ℕ) (wanted : Wire36) (nonfull : wanted ≠ full36)
    (matchRows : ∀ r : Fin 36, wanted.getLsbD r.val = (gates.foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)])
      (wires r)).getD output false) :
    build ops36 wanted gates.length available := by
  induction gates generalizing available wires size with
  | nil =>
    obtain ⟨word, adm, val⟩ := covers output
    have eq : word = wanted := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; exact (val ⟨i, hi⟩).trans (matchRows ⟨i, hi⟩).symm
    subst word; exact adm.resolve_left nonfull
  | cons g gates ih =>
    obtain ⟨after, word, step, adm, val⟩ := emit_gate g (supported g (by simp)) available anchor wires covers
    have sub := step_subset step
    have nextAnchor := sub anchor
    have next := ih (fun g hg => supported g (by simp [hg])) after nextAnchor (advance g wires)
      (size + 1) (fun r => by simp [advance, lengths])
      (advance_covers g available after wires size lengths covers sub nextAnchor word adm val)
      (by simpa only [List.foldl_cons, advance, gateValue] using matchRows)
    exact step_build step wanted gates.length next

private def row36 (r : Fin 36) : List Bool :=
  oneEach (⟨r.val / 6, by have := r.isLt; omega⟩ : Fin 6) (⟨r.val % 6, by omega⟩ : Fin 6)

private theorem rows_cover36 : Covers initial36 row36 := by
  intro j
  by_cases inside : j < 12
  · let k : Fin 12 := ⟨j, inside⟩
    refine ⟨in36 k, Or.inr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))), ?_⟩
    change ∀ r : Fin 36, (in36 k).getLsbD r.val = (row36 r).getD k.val false
    clear_value k; clear inside j
    fin_cases k <;> decide +kernel
  · refine ⟨0, Or.inr (Finset.mem_insert_self _ _), ?_⟩
    intro r
    have hl : (row36 r).length = 12 := by simp [row36, oneEach]
    have late : (row36 r).length ≤ j := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none late]

private def goal36 : Wire36 := {T}

private theorem full_build36 (C : Circuit) (basis : Monotone2 C)
    (fits : Represents (fun (i j : Fin 6) => ({T} : ℕ).testBit (6 * i.val + j.val)) C) :
    build ops36 goal36 C.size initial36 := by
  apply fold36 C.gates basis initial36 (Finset.mem_insert_self _ _) row36 12
    (fun r => by simp [row36, oneEach]) rows_cover36 C.output goal36 (by decide)
  intro r
  change goal36.getLsbD r.val = C.eval (row36 r)
  unfold row36
  rw [fits]
  have hb : r.val < 36 := r.isLt
  have hdiv : 6 * (r.val / 6) + r.val % 6 = r.val := by omega
  dsimp only
  rw [hdiv]
  simp only [goal36, show ({T} : Wire36) = BitVec.ofNat 36 {T} from rfl, BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and]

private abbrev Good {{w : ℕ}} (x : BitVec w) : Prop := x ≠ 0 ∧ x ≠ BitVec.allOnes w
private def kept {{u v : ℕ}} (f : BitVec u → BitVec v) (s : Finset (BitVec u)) : Finset (BitVec v) :=
  (s.image f).filter Good
private def lost {{u v : ℕ}} (f : BitVec u → BitVec v) (s : Finset (BitVec u)) : Finset (BitVec u) :=
  s.filter fun x => f x = 0

private theorem kept_mem {{u v : ℕ}} {{f : BitVec u → BitVec v}} {{s : Finset (BitVec u)}} {{x : BitVec u}}
    (member : x ∈ s) (good : Good (f x)) : f x ∈ kept f s :=
  Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ member, good⟩

private theorem after_to_before {{u v : ℕ}} {{f : BitVec u → BitVec v}}
    (after : Finset (BitVec u)) (a b z : BitVec u)
    (produced : Good (f z) → f z ∈ kept f (predecessor after a b z)) :
    kept f after ⊆ kept f (predecessor after a b z) := by
  intro w hw
  obtain ⟨himage, good⟩ := Finset.mem_filter.mp hw
  obtain ⟨original, present, rfl⟩ := Finset.mem_image.mp himage
  by_cases eq : original = z
  · subst original; exact produced good
  · exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq, present⟩))) good

private theorem after_with_new {{u v : ℕ}} {{f : BitVec u → BitVec v}}
    (after : Finset (BitVec u)) (a b z : BitVec u) :
    kept f after ⊆ insert (f z) (kept f (predecessor after a b z)) := by
  intro w hw
  obtain ⟨himage, good⟩ := Finset.mem_filter.mp hw
  obtain ⟨original, present, rfl⟩ := Finset.mem_image.mp himage
  by_cases eq : original = z
  · subst original; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨eq, present⟩))) good)

private theorem proj_cases {{v : ℕ}} {{a b z : BitVec v}}
    (rel : z = a &&& b ∨ z = a ||| b)
    (skip : ¬ (Good a ∧ Good b ∧ a ≠ b ∧ Good z))
    (nz : Good z) : z = a ∨ z = b := by
  by_cases aa : Good a
  · by_cases bb : Good b
    · have eq : a = b := by by_contra diff; exact skip ⟨aa, bb, diff, nz⟩
      subst b; rcases rel with h | h
      · exact Or.inl (h.trans BitVec.and_self)
      · exact Or.inr (h.trans BitVec.or_self)
    · have bad : b = 0 ∨ b = BitVec.allOnes v := by
        by_contra h; exact h (Or.inl (by by_contra b0; exact bb ⟨b0, fun bf => h (Or.inr bf)⟩))
      rcases bad with rfl | rfl
      · rcases rel with h | h
        · exact False.elim (nz.1 (h.trans BitVec.and_zero))
        · exact Or.inl (h.trans BitVec.or_zero)
      · rcases rel with h | h
        · exact Or.inl (h.trans BitVec.and_allOnes)
        · exact False.elim (nz.2 (h.trans BitVec.or_allOnes))
  · have bad : a = 0 ∨ a = BitVec.allOnes v := by
      by_contra h; exact h (Or.inl (by by_contra a0; exact aa ⟨a0, fun af => h (Or.inr af)⟩))
    rcases bad with rfl | rfl
    · rcases rel with h | h
      · exact False.elim (nz.1 (h.trans BitVec.zero_and))
      · exact Or.inr (h.trans BitVec.zero_or)
    · rcases rel with h | h
      · exact Or.inr (h.trans BitVec.allOnes_and)
      · exact False.elim (nz.2 (h.trans BitVec.allOnes_or))

private theorem lost_allowed {{u v : ℕ}} {{f : BitVec u → BitVec v}}
    {{after : Finset (BitVec u)}} {{a b z : BitVec u}} (notA : f a ≠ 0) (notB : f b ≠ 0) :
    (lost f (predecessor after a b z)).card ≤ (lost f after).card := by
  apply Finset.card_le_card; intro w hw
  obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨?_, eq⟩
  rcases Finset.mem_insert.mp mem with rfl | mem
  · exact False.elim (notA eq)
  rcases Finset.mem_insert.mp mem with rfl | mem
  · exact False.elim (notB eq)
  · exact (Finset.mem_erase.mp mem).2

private theorem lost_bound {{u v : ℕ}} {{f : BitVec u → BitVec v}}
    {{after : Finset (BitVec u)}} {{a b z : BitVec u}}
    (consumed : z ∈ after) (zeroResult : f a = 0 → f b = 0 → f z = 0) :
    (lost f (predecessor after a b z)).card ≤ (lost f after).card + 1 := by
  classical
  by_cases az : f a = 0
  · by_cases bz : f b = 0
    · have zz := zeroResult az bz
      have contain : lost f (predecessor after a b z) ⊆ insert a (insert b ((lost f after).erase z)) := by
        intro w mem; obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · obtain ⟨ne, prior⟩ := Finset.mem_erase.mp old
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne, Finset.mem_filter.mpr ⟨prior, eq⟩⟩))
      have c₀ := Finset.card_le_card contain
      have c₁ := Finset.card_insert_le (s := insert b ((lost f after).erase z)) (a := a)
      have c₂ := Finset.card_insert_le (s := (lost f after).erase z) (a := b)
      have c₃ : ((lost f after).erase z).card + 1 = (lost f after).card :=
        Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨consumed, zz⟩ : z ∈ lost f after)
      omega
    · have sub : lost f (predecessor after a b z) ⊆ insert a (lost f after) := by
        intro w mem; obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
        rcases Finset.mem_insert.mp old with rfl | old
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp old with rfl | old
        · exact False.elim (bz eq)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp old).2, eq⟩)
      exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  · have sub : lost f (predecessor after a b z) ⊆ insert b (lost f after) := by
      intro w mem; obtain ⟨old, eq⟩ := Finset.mem_filter.mp mem
      rcases Finset.mem_insert.mp old with rfl | old
      · exact False.elim (az eq)
      rcases Finset.mem_insert.mp old with rfl | old
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp old).2, eq⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

private theorem project_used {{u v : ℕ}} (f : BitVec u → BitVec v)
    (fAnd : ∀ a b, f (a &&& b) = f a &&& f b)
    (fOr : ∀ a b, f (a ||| b) = f a ||| f b)
    {{g : BitVec u}} (good : Good (f g)) {{n : ℕ}} {{s : Finset (BitVec u)}}
    (used : Used goodOps g n s) :
    ∃ k, k + (lost f s).card ≤ n ∧ build goodOps (f g) k (kept f s) := by
  induction n generalizing s with
  | zero =>
    change s = {{g}} at used; subst s
    have empty : lost f ({{g}} : Finset (BitVec u)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro w hw
      obtain ⟨mem, h0⟩ := Finset.mem_filter.mp hw
      exact good.1 ((Finset.mem_singleton.mp mem) ▸ h0)
    exact ⟨0, by rw [empty]; simp, kept_mem (Finset.mem_singleton_self _) good⟩
  | succ n ih =>
    obtain ⟨after, a, b, z, ab, za, zb, valid, consumed, rest, rfl⟩ := used
    obtain ⟨k, size, derivation⟩ := ih rest
    have rel : f z = f a &&& f b ∨ f z = f a ||| f b := by
      have first := (Finset.mem_filter.mp valid).1
      rcases Finset.mem_insert.mp first with eq | eq
      · exact Or.inl (by rw [eq, fAnd])
      · exact Or.inr (by rw [Finset.mem_singleton.mp eq, fOr])
    by_cases charge : Good (f a) ∧ Good (f b) ∧ f a ≠ f b ∧ Good (f z)
    · obtain ⟨ag, bg, neq, zg⟩ := charge
      have count := lost_allowed (after := after) (z := z) ag.1 bg.1
      refine ⟨k + 1, by omega, Or.inr ⟨f a, ?_, f b, ?_, neq, f z, ?_, ?_⟩⟩
      · exact kept_mem (Finset.mem_insert_self _ _) ag
      · exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) bg
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (rel.imp_right Finset.mem_singleton.mpr), zg⟩
      · exact build_more_inputs _ _ _ (after_with_new after a b z) derivation
    · have count : (lost f (predecessor after a b z)).card ≤ (lost f after).card + 1 := by
        apply lost_bound consumed; intro az bz
        rcases rel with r | r
        · rw [r, az, bz]; exact BitVec.zero_and
        · rw [r, az, bz]; exact BitVec.zero_or
      refine ⟨k, by omega, build_more_inputs _ _ _ (after_to_before after a b z ?_) derivation⟩
      intro nz
      rcases proj_cases rel charge nz with eq | eq
      · rw [eq] at nz ⊢; exact kept_mem (Finset.mem_insert_self _ _) nz
      · rw [eq] at nz ⊢; exact kept_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) nz

private theorem build_order {{w p q : ℕ}} {{target : BitVec w}} {{n : ℕ}} {{s : Finset (BitVec w)}}
    (h : build goodOps target n s)
    (ord : ∀ x ∈ s, x.getLsbD p ≤ x.getLsbD q) :
    target.getLsbD p ≤ target.getLsbD q := by
  induction n generalizing s with
  | zero => exact ord target h
  | succ n ih =>
    rcases h with smaller | ⟨a, ma, b, mb, _, z, zop, rest⟩
    · exact ih smaller ord
    · apply ih rest; intro wire member
      rcases Finset.mem_insert.mp member with rfl | old
      · have comp : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) ∧ (a || b) ≤ (c || d) := by decide +kernel
        have both := comp _ _ _ _ (ord a ma) (ord b mb)
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp zop).1 with eq | eq
        · rw [eq]; simpa only [BitVec.getLsbD_and] using both.1
        · rw [Finset.mem_singleton.mp eq]; simpa only [BitVec.getLsbD_or] using both.2
      · exact ord wire old

private theorem input_forced {{p q : ℕ}} {{x : Wire36}} {{s : Finset Wire36}} {{n : ℕ}}
    (b : build ops36 goal36 n s) (sub : s ⊆ initial36)
    (ptrue : goal36.getLsbD p = true) (qfalse : goal36.getLsbD q = false)
    (only : ∀ w ∈ initial36, w ≠ x → w.getLsbD p ≤ w.getLsbD q) :
    x ∈ s := by
  by_contra absent
  have contra := build_order b (fun w mem => only w (sub mem) (fun eq => absent (eq ▸ mem)))
  rw [ptrue, qfalse] at contra
  exact (by decide : ¬ true ≤ false) contra

private def packBy {{width n : ℕ}} (pick : Fin n → Fin width) (x : BitVec width) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun j => x.getLsbD (pick j).val))).cast List.length_ofFn

private theorem packBy_get {{width n : ℕ}} (pick : Fin n → Fin width) (x : BitVec width)
    (j : Fin n) : (packBy pick x).getLsbD j.val = x.getLsbD (pick j).val := by
  have inside : j.val < (List.ofFn (fun i => x.getLsbD (pick i).val)).length := by simp
  simp only [packBy, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, List.getElem_ofFn, Option.getD_some]

end Projection

-- Projected BST DAG certificate in W = BitVec {W2} ({R}x{C} submatrix, d={d} forced inputs dropped)
private abbrev W := BitVec {W2}

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec {P} := ((x >>> {P}) &&& ~~~x).setWidth {P}

private def cuts (ws : List W) : BitVec {P} := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec {P} := BitVec.allOnes {P}

private def goal : W := (BitVec.allOnes {P}) ++ (0 : BitVec {P})

private def pos36 : List (Fin 36) := {pos36_str}
private def neg36 : List (Fin 36) := {neg36_str}

private def sampIdx (i : Fin {W2}) : Fin 36 :=
  if i.val < {P} then neg36.getD (i.val % {NN}) 0
  else pos36.getD ((i.val - {P}) / {NN}) 0

private def project (x : Wire36) : W := packBy sampIdx x

private theorem project_and (a b : Wire36) : project (a &&& b) = project a &&& project b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let j : Fin {W2} := ⟨i, hi⟩
  change (project (a &&& b)).getLsbD j.val = (project a &&& project b).getLsbD j.val
  simp only [project, packBy_get, BitVec.getLsbD_and]

private theorem project_or (a b : Wire36) : project (a ||| b) = project a ||| project b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let j : Fin {W2} := ⟨i, hi⟩
  change (project (a ||| b)).getLsbD j.val = (project a ||| project b).getLsbD j.val
  simp only [project, packBy_get, BitVec.getLsbD_or]

private def rawInputs : List W := {raw_in_str}

private theorem goal_proj : project goal36 = goal := by decide +kernel

private theorem initial_proj : kept project initial36 ⊆ rawInputs.toFinset := by
  have listed : ∀ k : Fin 12, project (in36 k) = 0 ∨ project (in36 k) ∈ rawInputs.toFinset := by
    intro k; fin_cases k <;> decide +kernel
  have zeroP : project 0 = 0 := by decide +kernel
  intro w mem
  obtain ⟨him, hw⟩ := Finset.mem_filter.mp mem
  obtain ⟨orig, ori, rfl⟩ := Finset.mem_image.mp him
  rcases Finset.mem_insert.mp ori with rfl | raw
  · exact False.elim (hw.1 zeroP)
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp raw
    exact (listed k).resolve_left hw.1

{"".join(drop_defs)}
private def droppedList : List Wire36 := {drop_list_str}

{"".join(drop_need_proofs)}
private theorem projected_build {{n : ℕ}} (bound : n ≤ {k - 1})
    (b : build ops36 goal36 n initial36) :
    build basicOps goal {r_max} rawInputs.toFinset := by
  obtain ⟨m0, hm0, s, sub, use⟩ := extract_used ops36 goal36 n initial36 b
  have hgood : Good (project goal36) := by rw [goal_proj]; decide +kernel
  obtain ⟨m, hm, out⟩ := project_used project project_and project_or hgood use
{drop_mem_str}
  have hsubDrop : droppedList.toFinset ⊆ lost project s := by
    intro w hw
{sub_proof}
  have hcard : {d} ≤ (lost project s).card := by
    have hc : droppedList.toFinset.card = {d} := by decide +kernel
    rw [← hc]; exact Finset.card_le_card hsubDrop
  have hkept : kept project s ⊆ rawInputs.toFinset :=
    (Finset.filter_subset_filter _ (Finset.image_subset_image sub)).trans initial_proj
  have out2 : build goodOps goal {r_max} rawInputs.toFinset := by
    rw [goal_proj] at out
    exact build_more_fuel goodOps goal rawInputs.toFinset (by omega)
      (build_more_inputs goodOps goal m hkept out)
  exact build_mono_ops (fun a b z hz => by
    have h1 := (Finset.mem_filter.mp hz).1
    simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    simpa [Finset.mem_insert, Finset.mem_singleton] using h1) out2

private def singles {{α : Type}} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

private def pairs {{α : Type}} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

private theorem pick_one {{α : Type}} {{a : α}} {{ws : List α}} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

private theorem pick_two {{α : Type}} {{a b : α}} {{ws : List α}}
    (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

private def differs (i : Fin {P}) (w : W) : Prop :=
  w.getLsbD ({P} + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin {P}) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD ({P} + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD ({P} + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin {P}, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin {P}) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < {W2} := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {{k : ℕ}} {{ws : List W}} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes {P})[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

private theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z; simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

private def keepChoices {{α : Type}} (a b : α) (r : List α) : List (List α) :=
  [r, a :: r, b :: r, a :: b :: r]

private theorem recover_kept_map {{ids rIds : List ℕ}} {{aId bId : ℕ}} {{f : ℕ → W}}
    {{needed : Finset W}}
    (hp : ids.Perm (aId :: bId :: rIds)) (hn : (ids.map f).Nodup)
    (hs : (ids.map f).toFinset = insert (f aId) (insert (f bId) needed)) :
    ∃ kept ∈ keepChoices aId bId rIds, (kept.map f).Nodup ∧ (kept.map f).toFinset = needed := by
  have hpW : (ids.map f).Perm (f aId :: f bId :: rIds.map f) := hp.map f
  have habr := hpW.nodup_iff.mp hn
  have hbase : (ids.map f).toFinset = insert (f aId) (insert (f bId) (rIds.map f).toFinset) := by
    ext v; simp [hpW.mem_iff]
  have henne : ∀ v, v ∈ rIds.map f ↔ v ∈ needed ∧ v ≠ f aId ∧ v ≠ f bId := by
    intro v
    have he : (v ∈ insert (f aId) (insert (f bId) (rIds.map f).toFinset)) ↔
        v ∈ insert (f aId) (insert (f bId) needed) := by rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : f aId ∈ needed <;> by_cases hb : f bId ∈ needed
  · refine ⟨aId :: bId :: rIds, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨aId :: rIds, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨bId :: rIds, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨rIds, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

private theorem singleton_list {{ws : List W}} (hn : ws.Nodup) (hs : ws.toFinset = {{goal}}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

private inductive BST
  | e
  | n (v : ℕ) (l r : BST)

private def bstMem (x : ℕ) : BST → Bool
  | .e => false
  | .n v l r =>
    if x == v then true
    else if x < v then bstMem x l
    else bstMem x r

private def allBST (p : ℕ → Bool) : BST → Bool
  | .e => true
  | .n v l r => p v && allBST p l && allBST p r

private theorem allBST_mem {{p : ℕ → Bool}} {{t : BST}} {{x : ℕ}}
    (ha : allBST p t = true) (hm : bstMem x t = true) : p x = true := by
  induction t with
  | e => simp [bstMem] at hm
  | n v l r ihl ihr =>
    simp only [allBST, Bool.and_eq_true] at ha
    simp only [bstMem] at hm
    split_ifs at hm with h1 h2
    · have : x = v := beq_iff_eq.mp h1; exact this ▸ ha.1.1
    · exact ihl ha.1.2 hm
    · exact ihr ha.2 hm

private inductive WArr
  | l (w : W)
  | b (lo hi : WArr)

private def wGet : ℕ → ℕ → WArr → W
  | _, _, .l w => w
  | 0, _, .b lo _ => wGet 0 0 lo
  | d + 1, i, .b lo hi => if i % 2 == 0 then wGet d (i / 2) lo else wGet d (i / 2) hi

private inductive IdBST
  | e
  | n (w : W) (id : ℕ) (l r : IdBST)

private def idOf (x : W) : IdBST → Option ℕ
  | .e => none
  | .n w id l r =>
    if x == w then some id
    else if x.toNat < w.toNat then idOf x l
    else idOf x r

private def wireArr : WArr :=
  {wire_arr_str}

private def wireW (i : ℕ) : W := wGet {D} i wireArr

private def wireIdTree : IdBST :=
  {wire_id_tree_str}

private def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + {B} * encode xs

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c =>
    if c == 0 then []
    else ((c % {B}) - 1) :: decode fuel (c / {B})

private theorem decode_encode : ∀ (fuel : ℕ) (xs : List ℕ),
    xs.length ≤ fuel → (∀ x ∈ xs, x + 1 < {B}) → decode fuel (encode xs) = xs := by
  intro fuel
  induction fuel with
  | zero => intro xs hl _; cases xs with | nil => rfl | cons => simp at hl
  | succ fuel ih =>
    intro xs hl hb
    cases xs with
    | nil => simp [encode, decode]
    | cons x xs =>
      have hx : x + 1 < {B} := hb x (by simp)
      have hne : (x + 1) + {B} * encode xs ≠ 0 := by omega
      have hmod : ((x + 1) + {B} * encode xs) % {B} = x + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : ((x + 1) + {B} * encode xs) / {B} = encode xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < {B}), Nat.div_eq_of_lt hx, Nat.zero_add]
      simp only [encode, decode, beq_iff_eq, hne, ite_false, hmod, Nat.add_sub_cancel, hdiv]
      congr 1
      exact ih xs (by simp at hl; omega) (fun y hy => hb y (by simp [hy]))

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private theorem insertNat_length (x : ℕ) (xs : List ℕ) :
    (insertNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [insertNat]; split_ifs <;> simp [ih]

private theorem mem_insertNat (x y : ℕ) (xs : List ℕ) :
    y ∈ insertNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons z zs ih =>
    simp only [insertNat]
    split_ifs with h
    · simp
    · simp only [List.mem_cons, ih]; tauto

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private theorem sortNat_length (xs : List ℕ) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertNat_length, ih]

private theorem mem_sortNat (y : ℕ) (xs : List ℕ) : y ∈ sortNat xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, mem_insertNat, ih]

private def strictSorted : List W → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x.toNat < y.toNat) && strictSorted (y :: rest)

private theorem strictSorted_lt {{x : W}} {{xs : List W}}
    (h : strictSorted (x :: xs) = true) : ∀ y ∈ xs, x.toNat < y.toNat := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy
  | cons z zs ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y hy)

private theorem strictSorted_nodup {{ws : List W}} (h : strictSorted ws = true) : ws.Nodup := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hlt := strictSorted_lt h
      simp only [strictSorted, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (hlt x hm), ih h.2⟩

private def inDead (tbl : BST) (w : W) (keptIds : List ℕ) : Bool :=
  match idOf w wireIdTree with
  | none => false
  | some wid =>
    wireW wid == w &&
    decide (wid + 1 < {B}) &&
    let nxt := sortNat (wid :: keptIds)
    decide (nxt.length ≤ {FUEL}) &&
    bstMem (encode nxt) tbl

private def checkPair (tbl : BST) (rem : ℕ) (aId bId : ℕ) (rIds : List ℕ) : Bool :=
  let a := wireW aId
  let b := wireW bId
  let r := rIds.map wireW
  let base := cuts r
  let sa := sep a
  let sb := sep b
  let lenR := rIds.length
  (ops a b).all fun w =>
    if w == a || w == b || r.elem w then true
    else
      let v := sep w ||| base
      (!(decide (lenR ≤ rem) && v == allP) || inDead tbl w rIds) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sa) == allP) || inDead tbl w (aId :: rIds)) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sb) == allP) || inDead tbl w (bId :: rIds)) &&
      (!(decide (lenR + 2 ≤ rem) && (v ||| sa ||| sb) == allP) || inDead tbl w (aId :: bId :: rIds))

private def checkState (tbl : BST) (rem : ℕ) (code : ℕ) : Bool :=
  let ids := decode {FUEL} code
  let ws := ids.map wireW
  strictSorted ws &&
  !(ws == [goal]) &&
  ids.all (fun i => decide (i + 1 < {B})) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

{"".join(dead_defs)}
private def dead : ℕ → BST
{dead_match}

{"".join(hvalid_defs)}
private theorem hvalid_all (r : ℕ) (hr : r < {r_max}) :
    allBST (checkState (dead r) r) (dead (r + 1)) = true := by
  match r with
{hvalid_match}

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode {FUEL} code).map wireW).toFinset = S

private theorem inDead_sound {{r : ℕ}} {{w : W}} {{keptIds : List ℕ}}
    (hb : ∀ i ∈ keptIds, i + 1 < {B})
    (h : inDead (dead r) w keptIds = true) :
    DeadCode r (insert w (keptIds.map wireW).toFinset) := by
  unfold inDead at h
  cases hid : idOf w wireIdTree with
  | none => simp [hid] at h
  | some wid =>
    simp only [hid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hw, hwid⟩, hlen, hmem⟩
    refine ⟨encode (sortNat (wid :: keptIds)), hmem, ?_⟩
    have hball : ∀ i ∈ sortNat (wid :: keptIds), i + 1 < {B} := by
      intro i hi; rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hwid
      · exact hb i hi
    rw [decode_encode {FUEL} _ hlen hball]
    ext u
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hw
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨wid, (mem_sortNat _ _).mpr (by simp), hw⟩
      · exact ⟨i, (mem_sortNat _ _).mpr (List.mem_cons_of_mem _ hi), rfl⟩

private theorem checkPair_sound {{r aId bId : ℕ}} {{rIds keptIds : List ℕ}} {{z : W}}
    (hcp : checkPair (dead r) r aId bId rIds = true)
    (hb : ∀ i ∈ aId :: bId :: rIds, i + 1 < {B})
    (hz : z ∈ basicOps (wireW aId) (wireW bId))
    (hnot : z ≠ wireW aId ∧ z ≠ wireW bId ∧ z ∉ rIds.map wireW)
    (hk : keptIds ∈ keepChoices aId bId rIds)
    (hlen : keptIds.length ≤ r)
    (hcut : cuts (z :: keptIds.map wireW) = allP) :
    DeadCode r (insert z (keptIds.map wireW).toFinset) := by
  unfold checkPair at hcp
  have hze := List.all_eq_true.mp hcp z (List.mem_toFinset.mp hz)
  have hcond : (z == wireW aId || z == wireW bId || (rIds.map wireW).elem z) = false := by
    simp [hnot.1, hnot.2.1, hnot.2.2]
  simp only [hcond, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hze
  have hbk : ∀ i ∈ keptIds, i + 1 < {B} := by
    simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact fun i hi => hb i (by simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact hb
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [cuts, List.foldr_cons] at hcut
    apply inDead_sound hbk
    rcases hze.1.1.1 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut)
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : ((sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3

private theorem dead_sound : ∀ r ≤ {r_max}, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
  intro r
  induction r with
  | zero => intro _ S ⟨code, hmem, _⟩ _; simp [dead, dead_0, bstMem] at hmem
  | succ r ih =>
    intro hr S ⟨code, hmem, hS⟩ hl
    have hchk := allBST_mem (hvalid_all r (by omega)) hmem
    unfold checkState at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hsort, hnegoal⟩, hallB⟩, hpairs⟩
    set ids := decode {FUEL} code
    have hndW : (ids.map wireW).Nodup := strictSorted_nodup hsort
    have hallB' : ∀ i ∈ ids, i + 1 < {B} := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i hi)
    rcases first_live hl with hdone | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · exact hnegoal (singleton_list hndW (hS.trans hdone))
    · have ha' : a ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ ha)
      have hb' : b ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ hb)
      obtain ⟨aId, haId, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨bId, hbId, rfl⟩ := List.mem_map.mp hb'
      have habId : aId ≠ bId := fun e => hab (e ▸ rfl)
      obtain ⟨rIds, hm, hp⟩ := pick_two haId hbId habId
      have go {{xId yId : ℕ}} (perm : ids.Perm (xId :: yId :: rIds))
          (hset : (ids.map wireW).toFinset = insert (wireW xId) (insert (wireW yId) needed))
          (hop : z ∈ basicOps (wireW xId) (wireW yId))
          (hpair : (xId, yId, rIds) ∈ pairs ids) : False := by
        obtain ⟨keptIds, hk, hnk, hfin⟩ := recover_kept_map perm hndW hset
        have hznew : z ∉ keptIds.map wireW := by
          intro hu; apply hout; rw [← hS, hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hndZ : (z :: keptIds.map wireW).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl' : live basicOps goal r (z :: keptIds.map wireW).toFinset := by simpa [hfin] using tail
        have hc := live_card hl'
        rw [List.toFinset_card_of_nodup hndZ, List.length_cons, List.length_map] at hc
        have hnot : z ≠ wireW xId ∧ z ≠ wireW yId ∧ z ∉ rIds.map wireW := by
          have hzout : z ∉ ids.map wireW := fun hu => hout (hS ▸ List.mem_toFinset.mpr hu)
          have hpW := (perm.map wireW).mem_iff (a := z)
          simp only [List.map_cons, List.mem_cons] at hpW
          exact ⟨fun e => hzout (hpW.mpr (.inl e)),
                 fun e => hzout (hpW.mpr (.inr (.inl e))),
                 fun hu => hzout (hpW.mpr (.inr (.inr hu)))⟩
        have hbx : ∀ i ∈ xId :: yId :: rIds, i + 1 < {B} := fun i hi =>
          hallB' i (perm.mem_iff.mpr hi)
        have hcp := List.all_eq_true.mp hpairs (xId, yId, rIds) hpair
        have hdc := checkPair_sound hcp hbx hop hnot hk (by omega) (cuts_full hl')
        exact ih (by omega) _ hdc (hfin ▸ tail)
      rcases hm with direct | swap
      · exact go hp (hS.trans hs) hz direct
      · exact go (hp.trans (.swap _ _ _)) (by rw [hS, hs, Finset.insert_comm])
          (ops_swap (wireW aId) (wireW bId) ▸ hz) swap

private theorem inputs_nodup : rawInputs.Nodup := by decide +kernel

private def inDeadList (tbl : BST) (l : List W) : Bool :=
  match l.mapM (fun w => idOf w wireIdTree) with
  | none => false
  | some ids =>
    ids.map wireW == l &&
    ids.all (fun i => decide (i + 1 < {B})) &&
    let s := sortNat ids
    decide (s.length ≤ {FUEL}) &&
    bstMem (encode s) tbl

private theorem inDeadList_sound {{r : ℕ}} {{l : List W}}
    (h : inDeadList (dead r) l = true) : DeadCode r l.toFinset := by
  unfold inDeadList at h
  cases hm : l.mapM (fun w => idOf w wireIdTree) with
  | none => simp [hm] at h
  | some ids =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hmap, hallB⟩, hlen, hmem⟩
    refine ⟨encode (sortNat ids), hmem, ?_⟩
    have hb : ∀ i ∈ sortNat ids, i + 1 < {B} := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i ((mem_sortNat i ids).mp hi))
    rw [decode_encode {FUEL} _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : rawInputs.sublists.all
    (fun l => decide ({SUB_K} < l.length) || (cuts l != allP) || inDeadList (dead {r_max}) l) = true := by
  decide +kernel

private theorem no_small (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 C) (hs : C.size ≤ {k - 1})
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C) : False := by
  have hb := projected_build hs (full_build36 C hm hr)
  obtain ⟨S, hsub, hl⟩ := compress hb
  let l := rawInputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcut := cuts_full (hlS ▸ hl)
  have hmem : l ∈ rawInputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have hlen : decide ({SUB_K} < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound {r_max} (le_refl _) S (hlS ▸ hdc) hl

end PEqualNP.Outside.{uid}_aux

theorem PEqualNP.Outside.{uid} : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ {k} ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C →
  {k} ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨{wit_str}, by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.{uid}_aux.no_small C hm (by omega) hr
"""
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, f"{uid}.lean")
    with open(path, "w") as f:
        f.write(lean)
    print(f"OK {path} k={k}")

if __name__ == "__main__":
    main()
