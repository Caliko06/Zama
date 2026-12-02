import PEqualNP.Defs

-- Read-once and induced-path argument taken from s66lem, open-goat/pequalnp-proofs pull 132823, Apache-2.0.
namespace PEqualNP.Outside.__UID___aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

inductive BTree where
  | leaf (i : ℕ)
  | and (l r : BTree)
  | or (l r : BTree)

def BTree.eval (x : List Bool) : BTree → Bool
  | .leaf i => x.getD i false
  | .and l r => l.eval x && r.eval x
  | .or l r => l.eval x || r.eval x

def BTree.leaves : BTree → Finset ℕ
  | .leaf i => {i}
  | .and l r => l.leaves ∪ r.leaves
  | .or l r => l.leaves ∪ r.leaves

def BTree.ReadOnce : BTree → Prop
  | .leaf _ => True
  | .and l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.leaves r.leaves
  | .or l r => l.ReadOnce ∧ r.ReadOnce ∧ Disjoint l.leaves r.leaves

lemma BTree.eval_mono (t : BTree) {x y : List Bool}
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    t.eval x = true → t.eval y = true := by
  induction t with
  | leaf i => exact h i
  | and l r ihl ihr =>
    simp only [BTree.eval, Bool.and_eq_true]
    exact fun ⟨hl, hr⟩ => ⟨ihl hl, ihr hr⟩
  | or l r ihl ihr =>
    simp only [BTree.eval, Bool.or_eq_true]
    exact fun hlr => hlr.elim (fun hl => Or.inl (ihl hl)) (fun hr => Or.inr (ihr hr))

lemma BTree.eval_congr (t : BTree) {x y : List Bool}
    (h : ∀ i ∈ t.leaves, x.getD i false = y.getD i false) :
    t.eval x = t.eval y := by
  induction t with
  | leaf i => exact h i (by simp [BTree.leaves])
  | and l r ihl ihr =>
    simp only [BTree.eval]
    rw [ihl (fun i hi => h i (by simp [BTree.leaves, hi])),
        ihr (fun i hi => h i (by simp [BTree.leaves, hi]))]
  | or l r ihl ihr =>
    simp only [BTree.eval]
    rw [ihl (fun i hi => h i (by simp [BTree.leaves, hi])),
        ihr (fun i hi => h i (by simp [BTree.leaves, hi]))]

lemma BTree.eval_false_of_all_false (t : BTree) {x : List Bool}
    (h : ∀ i ∈ t.leaves, x.getD i false = false) :
    t.eval x = false := by
  induction t with
  | leaf i => exact h i (by simp [BTree.leaves])
  | and l r ihl ihr =>
    simp [BTree.eval, ihl (fun i hi => h i (by simp [BTree.leaves, hi]))]
  | or l r ihl ihr =>
    simp [BTree.eval, ihl (fun i hi => h i (by simp [BTree.leaves, hi])),
          ihr (fun i hi => h i (by simp [BTree.leaves, hi]))]

def solo (N k : ℕ) : List Bool :=
  List.ofFn (fun i : Fin N => decide (i.val = k))

lemma solo_getD (N k i : ℕ) :
    (solo N k).getD i false = decide (i < N ∧ i = k) := by
  unfold solo
  by_cases hi : i < N
  · simp [List.getD, hi]
  · simp [List.getD, hi]

lemma oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (oneEach u v).getD i false = (decide (i = u.val) || decide (i = n + v.val)) := by
  unfold oneEach
  by_cases hi : i < n
  · have h1 : (List.ofFn (fun j : Fin n => decide (j = u)) ++
        List.ofFn (fun j : Fin m => decide (j = v)))[i]? =
        some (decide ((⟨i, hi⟩ : Fin n) = u)) := by
      rw [List.getElem?_append_left (by simp [hi])]
      simp [hi]
    have hne : i ≠ n + v.val := by omega
    rw [List.getD, h1]
    simp [Fin.ext_iff, hne]
  · by_cases hi2 : i < n + m
    · have hsub : i - n < m := by omega
      have h1 : (List.ofFn (fun j : Fin n => decide (j = u)) ++
          List.ofFn (fun j : Fin m => decide (j = v)))[i]? =
          some (decide ((⟨i - n, hsub⟩ : Fin m) = v)) := by
        rw [List.getElem?_append_right (by simp; omega)]
        simp [hsub]
      have hne : i ≠ u.val := by omega
      have heq : (i - n = v.val) ↔ (i = n + v.val) := by omega
      rw [List.getD, h1]
      simp [Fin.ext_iff, hne, heq]
    · have hge : (List.ofFn (fun j : Fin n => decide (j = u)) ++
          List.ofFn (fun j : Fin m => decide (j = v))).length ≤ i := by simp; omega
      have h1 : (List.ofFn (fun j : Fin n => decide (j = u)) ++
          List.ofFn (fun j : Fin m => decide (j = v)))[i]? = none :=
        List.getElem?_eq_none hge
      have hne1 : i ≠ u.val := by omega
      have hne2 : i ≠ n + v.val := by omega
      rw [List.getD, h1]
      simp [hne1, hne2]

lemma BTree.eval_oneEach_of_solo_row {n m : ℕ} (t : BTree) (u : Fin n) (v : Fin m)
    (hs : t.eval (solo (n + m) u.val) = true) :
    t.eval (oneEach u v) = true := by
  refine t.eval_mono (fun i hi => ?_) hs
  rw [solo_getD] at hi
  simp only [decide_eq_true_eq] at hi
  rw [oneEach_getD, hi.2]
  simp

lemma BTree.eval_oneEach_of_solo_col {n m : ℕ} (t : BTree) (u : Fin n) (v : Fin m)
    (hs : t.eval (solo (n + m) (n + v.val)) = true) :
    t.eval (oneEach u v) = true := by
  refine t.eval_mono (fun i hi => ?_) hs
  rw [solo_getD] at hi
  simp only [decide_eq_true_eq] at hi
  rw [oneEach_getD, hi.2]
  simp

lemma BTree.eval_oneEach_eq_solo_col_of_notMem {n m : ℕ} (t : BTree) (u : Fin n) (v : Fin m)
    (hu : u.val ∉ t.leaves) :
    t.eval (oneEach u v) = t.eval (solo (n + m) (n + v.val)) := by
  apply t.eval_congr
  intro i hi
  rw [oneEach_getD, solo_getD]
  have hiu : i ≠ u.val := fun h => hu (h ▸ hi)
  by_cases hiv : i = n + v.val
  · subst hiv
    have hlt : n + v.val < n + m := by omega
    simp [hiu, hlt]
  · simp [hiu, hiv]

lemma BTree.eval_oneEach_eq_solo_row_of_notMem {n m : ℕ} (t : BTree) (u : Fin n) (v : Fin m)
    (hv : n + v.val ∉ t.leaves) :
    t.eval (oneEach u v) = t.eval (solo (n + m) u.val) := by
  apply t.eval_congr
  intro i hi
  rw [oneEach_getD, solo_getD]
  have hiv : i ≠ n + v.val := fun h => hv (h ▸ hi)
  by_cases hiu : i = u.val
  · subst hiu
    have hlt : u.val < n + m := by omega
    simp [hiv, hlt]
  · simp [hiu, hiv]

theorem BTree.no_P4 {n m : ℕ} (t : BTree) (hro : t.ReadOnce)
    (u0 u1 : Fin n) (v0 v1 : Fin m)
    (hr0 : t.eval (solo (n + m) u0.val) = false)
    (hr1 : t.eval (solo (n + m) u1.val) = false)
    (hc0 : t.eval (solo (n + m) (n + v0.val)) = false)
    (hc1 : t.eval (solo (n + m) (n + v1.val)) = false)
    (h00 : t.eval (oneEach u0 v0) = true)
    (h10 : t.eval (oneEach u1 v0) = true)
    (h01 : t.eval (oneEach u0 v1) = true) :
    t.eval (oneEach u1 v1) = true := by
  induction t with
  | leaf i =>
    simp only [BTree.eval, oneEach_getD, Bool.or_eq_true, decide_eq_true_eq] at h00
    rcases h00 with rfl | rfl
    · rw [BTree.eval, solo_getD] at hr0
      simp [show u0.val < n + m by omega] at hr0
    · rw [BTree.eval, solo_getD] at hc0
      simp [show n + v0.val < n + m by omega] at hc0
  | or l r ihl ihr =>
    obtain ⟨hrol, hror, hdisj⟩ := hro
    simp only [BTree.eval, Bool.or_eq_false_iff] at hr0 hr1 hc0 hc1
    simp only [BTree.eval, Bool.or_eq_true] at h00 h10 h01 ⊢
    rcases h00 with hl00 | hr00
    · have hu0 : u0.val ∈ l.leaves := by
        by_contra hnot
        rw [l.eval_oneEach_eq_solo_col_of_notMem u0 v0 hnot] at hl00
        rw [hc0.1] at hl00; exact Bool.false_ne_true hl00
      have hv0 : n + v0.val ∈ l.leaves := by
        by_contra hnot
        rw [l.eval_oneEach_eq_solo_row_of_notMem u0 v0 hnot] at hl00
        rw [hr0.1] at hl00; exact Bool.false_ne_true hl00
      have hu0r : u0.val ∉ r.leaves := Finset.disjoint_left.mp hdisj hu0
      have hv0r : n + v0.val ∉ r.leaves := Finset.disjoint_left.mp hdisj hv0
      have hl10 : l.eval (oneEach u1 v0) = true := h10.resolve_right fun h => by
        rw [r.eval_oneEach_eq_solo_row_of_notMem u1 v0 hv0r, hr1.2] at h
        exact Bool.false_ne_true h
      have hl01 : l.eval (oneEach u0 v1) = true := h01.resolve_right fun h => by
        rw [r.eval_oneEach_eq_solo_col_of_notMem u0 v1 hu0r, hc1.2] at h
        exact Bool.false_ne_true h
      exact Or.inl (ihl hrol hr0.1 hr1.1 hc0.1 hc1.1 hl00 hl10 hl01)
    · have hu0 : u0.val ∈ r.leaves := by
        by_contra hnot
        rw [r.eval_oneEach_eq_solo_col_of_notMem u0 v0 hnot] at hr00
        rw [hc0.2] at hr00; exact Bool.false_ne_true hr00
      have hv0 : n + v0.val ∈ r.leaves := by
        by_contra hnot
        rw [r.eval_oneEach_eq_solo_row_of_notMem u0 v0 hnot] at hr00
        rw [hr0.2] at hr00; exact Bool.false_ne_true hr00
      have hu0l : u0.val ∉ l.leaves := Finset.disjoint_right.mp hdisj hu0
      have hv0l : n + v0.val ∉ l.leaves := Finset.disjoint_right.mp hdisj hv0
      have hr10 : r.eval (oneEach u1 v0) = true := h10.resolve_left fun h => by
        rw [l.eval_oneEach_eq_solo_row_of_notMem u1 v0 hv0l, hr1.1] at h
        exact Bool.false_ne_true h
      have hr01 : r.eval (oneEach u0 v1) = true := h01.resolve_left fun h => by
        rw [l.eval_oneEach_eq_solo_col_of_notMem u0 v1 hu0l, hc1.1] at h
        exact Bool.false_ne_true h
      exact Or.inr (ihr hror hr0.2 hr1.2 hc0.2 hc1.2 hr00 hr10 hr01)
  | and l r _ _ =>
    obtain ⟨_, _, hdisj⟩ := hro
    simp only [BTree.eval, Bool.and_eq_true] at h00 h10 h01 ⊢
    by_cases hu0l : u0.val ∈ l.leaves
    · have hu0r : u0.val ∉ r.leaves := Finset.disjoint_left.mp hdisj hu0l
      have hv0r : n + v0.val ∈ r.leaves := by
        by_contra hnot
        have hfalse : r.eval (oneEach u0 v0) = false := by
          apply r.eval_false_of_all_false
          intro i hi
          rw [oneEach_getD]
          have h1 : i ≠ u0.val := fun h => hu0r (h ▸ hi)
          have h2 : i ≠ n + v0.val := fun h => hnot (h ▸ hi)
          simp [h1, h2]
        rw [hfalse] at h00; exact Bool.false_ne_true h00.2
      have hv0l : n + v0.val ∉ l.leaves := Finset.disjoint_right.mp hdisj hv0r
      have hl1 : l.eval (solo (n + m) u1.val) = true := by
        rw [← l.eval_oneEach_eq_solo_row_of_notMem u1 v0 hv0l]; exact h10.1
      have hr1' : r.eval (solo (n + m) (n + v1.val)) = true := by
        rw [← r.eval_oneEach_eq_solo_col_of_notMem u0 v1 hu0r]; exact h01.2
      exact ⟨l.eval_oneEach_of_solo_row u1 v1 hl1, r.eval_oneEach_of_solo_col u1 v1 hr1'⟩
    · have hv0l : n + v0.val ∈ l.leaves := by
        by_contra hnot
        have hfalse : l.eval (oneEach u0 v0) = false := by
          apply l.eval_false_of_all_false
          intro i hi
          rw [oneEach_getD]
          have h1 : i ≠ u0.val := fun h => hu0l (h ▸ hi)
          have h2 : i ≠ n + v0.val := fun h => hnot (h ▸ hi)
          simp [h1, h2]
        rw [hfalse] at h00; exact Bool.false_ne_true h00.1
      have hv0r : n + v0.val ∉ r.leaves := Finset.disjoint_left.mp hdisj hv0l
      have hl1' : l.eval (solo (n + m) (n + v1.val)) = true := by
        rw [← l.eval_oneEach_eq_solo_col_of_notMem u0 v1 hu0l]; exact h01.1
      have hr1' : r.eval (solo (n + m) u1.val) = true := by
        rw [← r.eval_oneEach_eq_solo_row_of_notMem u1 v0 hv0r]; exact h10.2
      exact ⟨l.eval_oneEach_of_solo_col u1 v1 hl1', r.eval_oneEach_of_solo_row u1 v1 hr1'⟩

def wiresStep (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma wiresStep_append (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresStep (gs ++ [g]) x =
      wiresStep gs x ++ [g.op.eval (g.inputs.map fun i => (wiresStep gs x).getD i false)] := by
  simp [wiresStep, List.foldl_append]

lemma wiresStep_len (gs : List Gate) (x : List Bool) :
    (wiresStep gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wiresStep]
  | append_singleton gs g ih =>
    rw [wiresStep_append, List.length_append, ih]; simp; omega

lemma wiresStep_getD_lt (gs : List Gate) (g : Gate) (x : List Bool) {w : ℕ}
    (hw : w < x.length + gs.length) :
    (wiresStep (gs ++ [g]) x).getD w false = (wiresStep gs x).getD w false := by
  rw [wiresStep_append]
  have hlen : w < (wiresStep gs x).length := by rw [wiresStep_len]; exact hw
  simp [List.getD, List.getElem?_append_left hlen]

lemma wiresStep_getD_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (wiresStep (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (wiresStep gs x).getD i false) := by
  rw [wiresStep_append]
  have hlen : (wiresStep gs x).length = x.length + gs.length := wiresStep_len gs x
  simp [List.getD, hlen]

lemma wiresStep_mono (gs : List Gate)
    (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    {x y : List Bool} (hxy : ∀ i, x.getD i false = true → y.getD i false = true)
    (hlen : x.length = y.length) :
    ∀ i, (wiresStep gs x).getD i false = true → (wiresStep gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => simpa [wiresStep] using hxy
  | append_singleton gs g ih =>
    have hM' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hM g' (by simp [hg'])
    have ih' := ih hM'
    have hg := hM g (by simp)
    intro i hi
    by_cases hlt : i < x.length + gs.length
    · rw [wiresStep_getD_lt gs g x hlt] at hi
      rw [wiresStep_getD_lt gs g y (by omega)]
      exact ih' i hi
    · by_cases heq : i = x.length + gs.length
      · subst heq
        rw [wiresStep_getD_last] at hi
        rw [show x.length + gs.length = y.length + gs.length by omega, wiresStep_getD_last]
        rcases hg.1 with hop | hop
        · rw [hop] at hi ⊢
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hi ⊢
          rintro _ ⟨j, hj, rfl⟩
          exact ih' j (hi _ ⟨j, hj, rfl⟩)
        · rw [Set.mem_singleton_iff] at hop
          rw [hop] at hi ⊢
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hi ⊢
          rcases hi with ⟨_, ⟨j, hj, rfl⟩, htrue⟩
          exact ⟨_, ⟨j, hj, rfl⟩, ih' j htrue⟩
      · have hge : (wiresStep (gs ++ [g]) x).length ≤ i := by rw [wiresStep_len]; simp; omega
        simp [List.getD, List.getElem?_eq_none hge] at hi

def wireDeps (N : ℕ) (gs : List Gate) : List (Finset ℕ) :=
  gs.foldl (fun ds g =>
    let d : Finset ℕ := (g.inputs.map fun i => ds.getD i ∅).foldr (· ∪ ·) ∅
    ds ++ [d]) (List.ofFn (fun i : Fin N => ({i.val} : Finset ℕ)))

lemma wireDeps_append (N : ℕ) (gs : List Gate) (g : Gate) :
    wireDeps N (gs ++ [g]) =
      wireDeps N gs ++ [(g.inputs.map fun i => (wireDeps N gs).getD i ∅).foldr (· ∪ ·) ∅] := by
  simp [wireDeps, List.foldl_append]

lemma wireDeps_len (N : ℕ) (gs : List Gate) :
    (wireDeps N gs).length = N + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wireDeps]
  | append_singleton gs g ih => rw [wireDeps_append, List.length_append, ih]; simp; omega

lemma wireDeps_getD_lt (N : ℕ) (gs : List Gate) (g : Gate) {w : ℕ} (hw : w < N + gs.length) :
    (wireDeps N (gs ++ [g])).getD w ∅ = (wireDeps N gs).getD w ∅ := by
  rw [wireDeps_append]
  have hlen : w < (wireDeps N gs).length := by rw [wireDeps_len]; exact hw
  simp [List.getD, List.getElem?_append_left hlen]

lemma wireDeps_getD_last (N : ℕ) (gs : List Gate) (g : Gate) :
    (wireDeps N (gs ++ [g])).getD (N + gs.length) ∅ =
      (g.inputs.map fun i => (wireDeps N gs).getD i ∅).foldr (· ∪ ·) ∅ := by
  rw [wireDeps_append]
  have hlen : (wireDeps N gs).length = N + gs.length := wireDeps_len N gs
  simp [List.getD, hlen]

lemma mem_foldr_union_iff {α β : Type} [DecidableEq β] (f : α → Finset β) (l : List α) (x : β) :
    x ∈ (l.map f).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨a, ha, hx⟩)
      · exact ⟨b, Or.inl rfl, h⟩
      · exact ⟨a, Or.inr ha, hx⟩
    · rintro ⟨a, rfl | ha, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨a, ha, hx⟩

lemma wiresStep_congr_deps (N : ℕ) (gs : List Gate) {x y : List Bool}
    (hx : x.length = N) (hy : y.length = N) :
    ∀ w, (∀ i ∈ (wireDeps N gs).getD w ∅, x.getD i false = y.getD i false) →
      (wiresStep gs x).getD w false = (wiresStep gs y).getD w false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro w h
    by_cases hw : w < N
    · have hmem : w ∈ (wireDeps N []).getD w ∅ := by
        simp [wireDeps, List.getD, hw]
      simpa [wiresStep] using h w hmem
    · simp [wiresStep, List.getD, List.getElem?_eq_none (by omega : x.length ≤ w),
            List.getElem?_eq_none (by omega : y.length ≤ w)]
  | append_singleton gs g ih =>
    intro w h
    by_cases hlt : w < N + gs.length
    · rw [wiresStep_getD_lt gs g x (by omega), wiresStep_getD_lt gs g y (by omega)]
      rw [wireDeps_getD_lt N gs g hlt] at h
      exact ih w h
    · by_cases heq : w = N + gs.length
      · subst heq
        rw [show N + gs.length = x.length + gs.length by omega, wiresStep_getD_last]
        rw [show x.length + gs.length = y.length + gs.length by omega, wiresStep_getD_last]
        rw [wireDeps_getD_last] at h
        congr 1
        apply List.map_congr_left
        intro a ha
        apply ih a
        intro i hi
        exact h i ((mem_foldr_union_iff (fun k => (wireDeps N gs).getD k ∅) g.inputs i).mpr ⟨a, ha, hi⟩)
      · simp [List.getD,
              List.getElem?_eq_none (by rw [wiresStep_len]; simp; omega : (wiresStep (gs ++ [g]) x).length ≤ w),
              List.getElem?_eq_none (by rw [wiresStep_len]; simp; omega : (wiresStep (gs ++ [g]) y).length ≤ w)]

theorem deps_card_and_readOnce (N : ℕ) (gs : List Gate)
    (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ S : Finset ℕ,
      (S.biUnion (fun w => (wireDeps N gs).getD w ∅)).card ≤ S.card + gs.length ∧
      ((S.biUnion (fun w => (wireDeps N gs).getD w ∅)).card = S.card + gs.length →
        ∃ f : ℕ → BTree,
          (∀ w ∈ S, (f w).ReadOnce ∧ (f w).leaves = (wireDeps N gs).getD w ∅ ∧
            ∀ x : List Bool, x.length = N → (f w).eval x = (wiresStep gs x).getD w false) ∧
          (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → Disjoint (f w₁).leaves (f w₂).leaves)) := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro S
    have hbase : ∀ w, ((wireDeps N []).getD w ∅).card ≤ 1 := by
      intro w
      by_cases hw : w < N
      · simp [wireDeps, List.getD, hw]
      · simp [wireDeps, List.getD, List.getElem?_eq_none (by simp; omega : (List.ofFn (fun i : Fin N => ({i.val} : Finset ℕ))).length ≤ w)]
    have hcard : (S.biUnion (fun w => (wireDeps N []).getD w ∅)).card ≤ S.card := by
      calc (S.biUnion (fun w => (wireDeps N []).getD w ∅)).card
          ≤ ∑ w ∈ S, ((wireDeps N []).getD w ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ S, 1 := Finset.sum_le_sum (fun w _ => hbase w)
        _ = S.card := by simp
    refine ⟨by simpa using hcard, ?_⟩
    intro heq
    simp only [List.length_nil, add_zero] at heq
    have hall1 : ∀ w ∈ S, w < N := by
      intro w hw
      by_contra hnot
      have h0 : ((wireDeps N []).getD w ∅).card = 0 := by
        simp [wireDeps, List.getD, List.getElem?_eq_none (by simp; omega : (List.ofFn (fun i : Fin N => ({i.val} : Finset ℕ))).length ≤ w)]
      have hlt : (S.biUnion (fun w => (wireDeps N []).getD w ∅)).card < S.card := by
        calc (S.biUnion (fun w => (wireDeps N []).getD w ∅)).card
            ≤ ∑ u ∈ S, ((wireDeps N []).getD u ∅).card := Finset.card_biUnion_le
          _ < ∑ _u ∈ S, 1 := Finset.sum_lt_sum (fun u _ => hbase u) ⟨w, hw, by omega⟩
          _ = S.card := by simp
      omega
    refine ⟨fun w => BTree.leaf w, ?_, ?_⟩
    · intro w hw
      have hlt := hall1 w hw
      refine ⟨trivial, ?_, ?_⟩
      · simp [BTree.leaves, wireDeps, List.getD, hlt]
      · intro x _; simp [BTree.eval, wiresStep]
    · intro w₁ _ w₂ _ hne
      simp [BTree.leaves, hne]
  | append_singleton gs g ih =>
    have hM' : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hM g' (by simp [hg'])
    have hg := hM g (by simp)
    have ih' := ih hM'
    intro S
    let top := N + gs.length
    by_cases htop : top ∈ S
    · let S0 := S.erase top
      let S' := S0 ∪ g.inputs.toFinset
      have hU_eq : S.biUnion (fun w => (wireDeps N (gs ++ [g])).getD w ∅) =
                   S'.biUnion (fun w => (wireDeps N gs).getD w ∅) := by
        ext i
        simp only [Finset.mem_biUnion, S', S0, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
        constructor
        · rintro ⟨w, hw, hi⟩
          by_cases hwt : w = top
          · subst hwt
            rw [wireDeps_getD_last] at hi
            obtain ⟨a, ha, hia⟩ := (mem_foldr_union_iff (fun k => (wireDeps N gs).getD k ∅) g.inputs i).mp hi
            exact ⟨a, Or.inr ha, hia⟩
          · by_cases hlt : w < top
            · rw [wireDeps_getD_lt N gs g hlt] at hi
              exact ⟨w, Or.inl ⟨hwt, hw⟩, hi⟩
            · have hge : (wireDeps N (gs ++ [g])).length ≤ w := by rw [wireDeps_len]; simp; omega
              simp [List.getD, List.getElem?_eq_none hge] at hi
        · rintro ⟨w, hw | hw, hi⟩
          · by_cases hlt : w < top
            · exact ⟨w, hw.2, by rw [wireDeps_getD_lt N gs g hlt]; exact hi⟩
            · have hge : (wireDeps N gs).length ≤ w := by rw [wireDeps_len]; omega
              simp [List.getD, List.getElem?_eq_none hge] at hi
          · refine ⟨top, htop, ?_⟩
            rw [wireDeps_getD_last]
            exact (mem_foldr_union_iff (fun k => (wireDeps N gs).getD k ∅) g.inputs i).mpr ⟨w, hw, hi⟩
      have hS'_card : S'.card ≤ S.card + 1 := by
        have h1 : S0.card + 1 = S.card := Finset.card_erase_add_one htop
        have h2 : S'.card ≤ S0.card + g.inputs.toFinset.card := Finset.card_union_le _ _
        have h3 : g.inputs.toFinset.card ≤ g.inputs.length := List.toFinset_card_le _
        have h4 := hg.2
        omega
      have ⟨hih_card, hih_eq⟩ := ih' S'
      have hmain_card : (S.biUnion (fun w => (wireDeps N (gs ++ [g])).getD w ∅)).card ≤
          S.card + (gs ++ [g]).length := by
        rw [hU_eq, List.length_append]; simp only [List.length_singleton]; omega
      refine ⟨hmain_card, ?_⟩
      intro heq
      rw [hU_eq, List.length_append] at heq
      simp only [List.length_singleton] at heq
      have hS'_eq : S'.card = S.card + 1 := by omega
      have h1 : S0.card + 1 = S.card := Finset.card_erase_add_one htop
      have h2 : S'.card ≤ S0.card + g.inputs.toFinset.card := Finset.card_union_le _ _
      have h3 : g.inputs.toFinset.card ≤ g.inputs.length := List.toFinset_card_le _
      have hlen2 : g.inputs.length = 2 := by have := hg.2; omega
      rcases hgl : g.inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [hgl] at hlen2
      have htf2 : ({a, b} : Finset ℕ).card = 2 := by
        have : g.inputs.toFinset = {a, b} := by simp [hgl]
        rw [← this]; omega
      have hab : a ≠ b := by
        intro h; subst h; simp at htf2
      have hdisj_S0 : Disjoint S0 ({a, b} : Finset ℕ) := by
        have htf : g.inputs.toFinset = {a, b} := by simp [hgl]
        have hS'u : S'.card = (S0 ∪ {a, b}).card := by
          have : S' = S0 ∪ {a, b} := by simp [S', htf]
          exact congrArg Finset.card this
        have hcard_u : (S0 ∪ {a, b}).card = S0.card + ({a, b} : Finset ℕ).card := by omega
        exact Finset.disjoint_iff_inter_eq_empty.mpr (by
          have := Finset.card_union_add_card_inter S0 {a, b}
          have : (S0 ∩ {a, b}).card = 0 := by omega
          exact Finset.card_eq_zero.mp this)
      have haS' : a ∈ S' := by simp [S', hgl]
      have hbS' : b ∈ S' := by simp [S', hgl]
      have hih_heq : (S'.biUnion (fun w => (wireDeps N gs).getD w ∅)).card = S'.card + gs.length := by omega
      obtain ⟨f', hf', hdisj'⟩ := hih_eq hih_heq
      have hfa := hf' a haS'
      have hfb := hf' b hbS'
      have hdisj_ab : Disjoint (f' a).leaves (f' b).leaves := hdisj' a haS' b hbS' hab
      let t_top : BTree := match g.op with
        | GateOp.and => BTree.and (f' a) (f' b)
        | _ => BTree.or (f' a) (f' b)
      have ht_ro : t_top.ReadOnce := by
        rcases hg.1 with hop | hop
        · simp [t_top, hop, BTree.ReadOnce, hfa.1, hfb.1, hdisj_ab]
        · rw [Set.mem_singleton_iff] at hop; simp [t_top, hop, BTree.ReadOnce, hfa.1, hfb.1, hdisj_ab]
      have ht_leaves : t_top.leaves = (wireDeps N (gs ++ [g])).getD top ∅ := by
        rw [wireDeps_getD_last, hgl]
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
        rcases hg.1 with hop | hop
        · simp [t_top, hop, BTree.leaves, hfa.2.1, hfb.2.1]
        · rw [Set.mem_singleton_iff] at hop; simp [t_top, hop, BTree.leaves, hfa.2.1, hfb.2.1]
      have ht_eval : ∀ x : List Bool, x.length = N → t_top.eval x = (wiresStep (gs ++ [g]) x).getD top false := by
        intro x hx
        rw [show top = x.length + gs.length by omega, wiresStep_getD_last, hgl]
        rcases hg.1 with hop | hop
        · simp [t_top, hop, BTree.eval, GateOp.eval, hfa.2.2 x hx, hfb.2.2 x hx]
        · rw [Set.mem_singleton_iff] at hop; simp [t_top, hop, BTree.eval, GateOp.eval, hfa.2.2 x hx, hfb.2.2 x hx]
      refine ⟨fun w => if w = top then t_top else f' w, ?_, ?_⟩
      · intro w hw
        by_cases hwt : w = top
        · subst hwt; simp only [↓reduceIte]; exact ⟨ht_ro, ht_leaves, ht_eval⟩
        · have hwS0 : w ∈ S0 := Finset.mem_erase.mpr ⟨hwt, hw⟩
          have hwS' : w ∈ S' := Finset.mem_union_left _ hwS0
          have hfw := hf' w hwS'
          have hw_lt : w < top := by
            by_contra hnot
            have hge : (wireDeps N gs).length ≤ w := by rw [wireDeps_len]; omega
            have h0 : (wireDeps N gs).getD w ∅ = ∅ := by simp [List.getD, List.getElem?_eq_none hge]
            have hlt : (S'.biUnion (fun u => (wireDeps N gs).getD u ∅)).card ≤ (S'.erase w).card + gs.length := by
              have hsub : S'.biUnion (fun u => (wireDeps N gs).getD u ∅) =
                  (S'.erase w).biUnion (fun u => (wireDeps N gs).getD u ∅) := by
                ext z; simp only [Finset.mem_biUnion, Finset.mem_erase]
                constructor
                · rintro ⟨u, hu, hz⟩
                  by_cases huw : u = w
                  · subst huw; rw [h0] at hz; simp at hz
                  · exact ⟨u, ⟨huw, hu⟩, hz⟩
                · rintro ⟨u, ⟨_, hu⟩, hz⟩; exact ⟨u, hu, hz⟩
              rw [hsub]; exact (ih' (S'.erase w)).1
            have : (S'.erase w).card + 1 = S'.card := Finset.card_erase_add_one hwS'
            omega
          simp only [hwt, ↓reduceIte]
          refine ⟨hfw.1, ?_, ?_⟩
          · rw [wireDeps_getD_lt N gs g hw_lt]; exact hfw.2.1
          · intro x hx
            rw [wiresStep_getD_lt gs g x (by omega)]
            exact hfw.2.2 x hx
      · intro w₁ hw₁ w₂ hw₂ hne
        by_cases h1t : w₁ = top
        · subst h1t
          have h2t : w₂ ≠ top := hne.symm
          have h2S0 : w₂ ∈ S0 := Finset.mem_erase.mpr ⟨h2t, hw₂⟩
          have h2S' : w₂ ∈ S' := Finset.mem_union_left _ h2S0
          have h2a : w₂ ≠ a := fun h => Finset.disjoint_left.mp hdisj_S0 h2S0 (by simp [h])
          have h2b : w₂ ≠ b := fun h => Finset.disjoint_left.mp hdisj_S0 h2S0 (by simp [h])
          simp only [↓reduceIte, h2t]
          rw [ht_leaves, wireDeps_getD_last, hgl]
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
          rw [← hfa.2.1, ← hfb.2.1]
          exact Finset.disjoint_union_left.mpr ⟨hdisj' a haS' w₂ h2S' h2a.symm, hdisj' b hbS' w₂ h2S' h2b.symm⟩
        · by_cases h2t : w₂ = top
          · subst h2t
            have h1S0 : w₁ ∈ S0 := Finset.mem_erase.mpr ⟨h1t, hw₁⟩
            have h1S' : w₁ ∈ S' := Finset.mem_union_left _ h1S0
            have h1a : w₁ ≠ a := fun h => Finset.disjoint_left.mp hdisj_S0 h1S0 (by simp [h])
            have h1b : w₁ ≠ b := fun h => Finset.disjoint_left.mp hdisj_S0 h1S0 (by simp [h])
            simp only [h1t, ↓reduceIte]
            rw [ht_leaves, wireDeps_getD_last, hgl]
            simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty]
            rw [← hfa.2.1, ← hfb.2.1]
            exact Finset.disjoint_union_right.mpr ⟨hdisj' w₁ h1S' a haS' h1a, hdisj' w₁ h1S' b hbS' h1b⟩
          · simp only [h1t, h2t, ↓reduceIte]
            exact hdisj' w₁ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1t, hw₁⟩))
              w₂ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2t, hw₂⟩)) hne
    · have hU_eq : S.biUnion (fun w => (wireDeps N (gs ++ [g])).getD w ∅) =
                   S.biUnion (fun w => (wireDeps N gs).getD w ∅) := by
        ext i; simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨w, hw, hi⟩
          have hwt : w ≠ top := fun h => htop (h ▸ hw)
          by_cases hlt : w < top
          · rw [wireDeps_getD_lt N gs g hlt] at hi; exact ⟨w, hw, hi⟩
          · have hge : (wireDeps N (gs ++ [g])).length ≤ w := by rw [wireDeps_len]; simp; omega
            simp [List.getD, List.getElem?_eq_none hge] at hi
        · rintro ⟨w, hw, hi⟩
          have hwt : w ≠ top := fun h => htop (h ▸ hw)
          by_cases hlt : w < top
          · exact ⟨w, hw, by rw [wireDeps_getD_lt N gs g hlt]; exact hi⟩
          · have hge : (wireDeps N gs).length ≤ w := by rw [wireDeps_len]; omega
            simp [List.getD, List.getElem?_eq_none hge] at hi
      have hle := (ih' S).1
      rw [hU_eq, List.length_append]; simp only [List.length_singleton]
      exact ⟨by omega, fun heq => by omega⟩

theorem not_RepSizeAtMost_of_ess_and_P4 {n m k : ℕ} (A : Fin n → Fin m → Bool)
    (er : Finset (Fin n)) (ec : Finset (Fin m))
    (hcard : k + 1 ≤ er.card + ec.card)
    (her : ∀ u ∈ er, ∃ (u' : Fin n) (v : Fin m), A u v = true ∧ A u' v = false)
    (hec : ∀ v ∈ ec, ∃ (u : Fin n) (v' : Fin m), A u v = true ∧ A u v' = false)
    (u0 u1 : Fin n) (v0 v1 : Fin m)
    (h00 : A u0 v0 = true) (h10 : A u1 v0 = true) (h01 : A u0 v1 = true) (h11 : A u1 v1 = false)
    (hr0 : ∃ v : Fin m, A u0 v = false) (hr1 : ∃ v : Fin m, A u1 v = false)
    (hc0 : ∃ u : Fin n, A u v0 = false) (hc1 : ∃ u : Fin n, A u v1 = false) :
    ¬ RepSizeAtMost A k := by
  rintro ⟨C, hM, hS, hR⟩
  have hM' : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hM
  let D := (wireDeps (n + m) C.gates).getD C.output ∅
  have hsubR : er.image (fun u : Fin n => u.val) ⊆ D := by
    intro i hi
    simp only [Finset.mem_image] at hi
    rcases hi with ⟨u, hu, rfl⟩
    by_contra hnot
    obtain ⟨u', v, htrue, hfalse⟩ := her u hu
    have hagree : ∀ j ∈ D, (oneEach u v).getD j false = (solo (n + m) (n + v.val)).getD j false := by
      intro j hj
      rw [oneEach_getD, solo_getD]
      have hju : j ≠ u.val := fun h => hnot (h ▸ hj)
      by_cases hjv : j = n + v.val
      · subst hjv; simp [hju, show n + v.val < n + m by omega]
      · simp [hju, hjv]
    have hlen1 : (oneEach u v).length = n + m := by simp [oneEach]
    have hlen2 : (solo (n + m) (n + v.val)).length = n + m := by simp [solo]
    have heq1 : (wiresStep C.gates (oneEach u v)).getD C.output false =
                (wiresStep C.gates (solo (n + m) (n + v.val))).getD C.output false :=
      wiresStep_congr_deps (n + m) C.gates hlen1 hlen2 C.output hagree
    have hmono : (wiresStep C.gates (solo (n + m) (n + v.val))).getD C.output false = true →
                 (wiresStep C.gates (oneEach u' v)).getD C.output false = true := by
      refine wiresStep_mono C.gates hM' (fun j hj => ?_) (by simp [solo, oneEach]) C.output
      rw [solo_getD] at hj; simp only [decide_eq_true_eq] at hj
      rw [oneEach_getD, hj.2]; simp
    have h1 : (wiresStep C.gates (oneEach u v)).getD C.output false = true := by
      have := hR u v; simpa [Circuit.eval, Circuit.wires, wiresStep, htrue] using this
    rw [heq1] at h1
    have h2 := hmono h1
    have h3 : (wiresStep C.gates (oneEach u' v)).getD C.output false = false := by
      have := hR u' v; simpa [Circuit.eval, Circuit.wires, wiresStep, hfalse] using this
    rw [h3] at h2; exact Bool.false_ne_true h2
  have hsubC : ec.image (fun v : Fin m => n + v.val) ⊆ D := by
    intro i hi
    simp only [Finset.mem_image] at hi
    rcases hi with ⟨v, hv, rfl⟩
    by_contra hnot
    obtain ⟨u, v', htrue, hfalse⟩ := hec v hv
    have hagree : ∀ j ∈ D, (oneEach u v).getD j false = (solo (n + m) u.val).getD j false := by
      intro j hj
      rw [oneEach_getD, solo_getD]
      have hjv : j ≠ n + v.val := fun h => hnot (h ▸ hj)
      by_cases hju : j = u.val
      · subst hju; simp [hjv, show u.val < n + m by omega]
      · simp [hju, hjv]
    have hlen1 : (oneEach u v).length = n + m := by simp [oneEach]
    have hlen2 : (solo (n + m) u.val).length = n + m := by simp [solo]
    have heq1 : (wiresStep C.gates (oneEach u v)).getD C.output false =
                (wiresStep C.gates (solo (n + m) u.val)).getD C.output false :=
      wiresStep_congr_deps (n + m) C.gates hlen1 hlen2 C.output hagree
    have hmono : (wiresStep C.gates (solo (n + m) u.val)).getD C.output false = true →
                 (wiresStep C.gates (oneEach u v')).getD C.output false = true := by
      refine wiresStep_mono C.gates hM' (fun j hj => ?_) (by simp [solo, oneEach]) C.output
      rw [solo_getD] at hj; simp only [decide_eq_true_eq] at hj
      rw [oneEach_getD, hj.2]; simp
    have h1 : (wiresStep C.gates (oneEach u v)).getD C.output false = true := by
      have := hR u v; simpa [Circuit.eval, Circuit.wires, wiresStep, htrue] using this
    rw [heq1] at h1
    have h2 := hmono h1
    have h3 : (wiresStep C.gates (oneEach u v')).getD C.output false = false := by
      have := hR u v'; simpa [Circuit.eval, Circuit.wires, wiresStep, hfalse] using this
    rw [h3] at h2; exact Bool.false_ne_true h2
  have hdisjRC : Disjoint (er.image (fun u : Fin n => u.val)) (ec.image (fun v : Fin m => n + v.val)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_image] at hi1 hi2
    rcases hi1 with ⟨u, _, rfl⟩
    rcases hi2 with ⟨v, _, hv⟩
    omega
  have hD_lb : k + 1 ≤ D.card := by
    have h1 : (er.image (fun u : Fin n => u.val) ∪ ec.image (fun v : Fin m => n + v.val)).card ≤ D.card :=
      Finset.card_le_card (Finset.union_subset hsubR hsubC)
    rw [Finset.card_union_of_disjoint hdisjRC,
        Finset.card_image_of_injective _ (fun _ _ h => Fin.ext h),
        Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by omega))] at h1
    omega
  have ⟨hD_ub, hD_eq⟩ := deps_card_and_readOnce (n + m) C.gates hM' {C.output}
  rw [Finset.singleton_biUnion, Finset.card_singleton] at hD_ub hD_eq
  change D.card ≤ 1 + C.gates.length at hD_ub
  have hS' : C.gates.length ≤ k := hS
  have heq : D.card = 1 + C.gates.length := by omega
  obtain ⟨f, hf, _⟩ := hD_eq heq
  obtain ⟨hro, _, heval⟩ := hf C.output (by simp)
  let t := f C.output
  have hte : ∀ u v, t.eval (oneEach u v) = A u v := fun u v => by
    have := heval (oneEach u v) (by simp [oneEach])
    have hr := hR u v
    simpa [Circuit.eval, Circuit.wires, wiresStep] using this.trans hr
  have hsr0 : t.eval (solo (n + m) u0.val) = false := by
    obtain ⟨v, hv⟩ := hr0
    cases h : t.eval (solo (n + m) u0.val)
    · rfl
    · have := t.eval_oneEach_of_solo_row u0 v h; rw [hte, hv] at this; exact absurd this Bool.false_ne_true
  have hsr1 : t.eval (solo (n + m) u1.val) = false := by
    obtain ⟨v, hv⟩ := hr1
    cases h : t.eval (solo (n + m) u1.val)
    · rfl
    · have := t.eval_oneEach_of_solo_row u1 v h; rw [hte, hv] at this; exact absurd this Bool.false_ne_true
  have hsc0 : t.eval (solo (n + m) (n + v0.val)) = false := by
    obtain ⟨u, hu⟩ := hc0
    cases h : t.eval (solo (n + m) (n + v0.val))
    · rfl
    · have := t.eval_oneEach_of_solo_col u v0 h; rw [hte, hu] at this; exact absurd this Bool.false_ne_true
  have hsc1 : t.eval (solo (n + m) (n + v1.val)) = false := by
    obtain ⟨u, hu⟩ := hc1
    cases h : t.eval (solo (n + m) (n + v1.val))
    · rfl
    · have := t.eval_oneEach_of_solo_col u v1 h; rw [hte, hu] at this; exact absurd this Bool.false_ne_true
  have hbad := BTree.no_P4 t hro u0 u1 v0 v1 hsr0 hsr1 hsc0 hsc1
    (by rw [hte]; exact h00) (by rw [hte]; exact h10) (by rw [hte]; exact h01)
  rw [hte, h11] at hbad
  exact Bool.false_ne_true hbad

end PEqualNP.Outside.__UID___aux
