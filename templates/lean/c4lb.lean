import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.C4Lower

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers PEqualNP.MetaComplexity.Helpers.PermInputs

def Lower {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop :=
  ∀ s, HasCircuitSize n f s → k ≤ s

def fix {n : ℕ} (f : (Fin n → Bool) → Bool) (p : Fin n) (b : Bool) :=
  fun x => f (Function.update x p b)

def Depends {n : ℕ} (f : (Fin n → Bool) → Bool) (p : Fin n) : Prop :=
  ∃ x, fix f p (!x p) x ≠ f x

def Varies {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ x y, f x ≠ f y

theorem support {n k : ℕ} {f : (Fin n → Bool) → Bool} (T : Finset (Fin n))
    (hdep : ∀ p ∈ T, Depends f p) (hk : k ≤ T.card - 1) : Lower f k := by
  intro s hs
  have := dep_lower_set n f T hdep s hs
  omega

theorem one {n k : ℕ} {f : (Fin (n + 1) → Bool) → Bool}
    (p : Fin (n + 1)) (b : Bool) (hd : Depends f p) (hv : Varies (fix f p b))
    (hk : 0 < k) (child : Lower (fix f p b) k) : Lower f (k + 1) := by
  intro s hs
  let σ := Equiv.swap p (Fin.last n)
  let g : (Fin (n + 1) → Bool) → Bool := fun x => f (x ∘ σ)
  have swap_twice (x : Fin (n + 1) → Bool) : (x ∘ σ) ∘ σ = x := by
    funext i
    simp [σ]
  have hlast : σ.symm (Fin.last n) = p := by
    simp [σ, Equiv.swap_apply_right]
  have hdep : Depends g (Fin.last n) := by
    obtain ⟨x, hx⟩ := hd
    refine ⟨x ∘ σ, ?_⟩
    simp only [fix, g]
    rw [Function.update_comp_equiv, hlast, swap_twice]
    simpa [σ, Equiv.swap_apply_right, fix] using hx
  let π : Fin n → Fin (n + 1) := fun i => σ i.castSucc
  have slice (x : Fin (n + 1) → Bool) : g (Fin.snoc (x ∘ π) b) = fix f p b x :=
    congrArg f (snoc_swap n p x b)
  have hc : ∃ x y : Fin n → Bool, g (Fin.snoc x b) ≠ g (Fin.snoc y b) := by
    obtain ⟨x, y, hxy⟩ := hv
    exact ⟨x ∘ π, y ∘ π, by rwa [slice, slice]⟩
  have reduce (t : ℕ) (ht : s ≤ t + 1) :
      HasCircuitSize (n + 1) (fix f p b) t := by
    obtain ⟨C, hfan, hsize, he⟩ := relabel_size (⇑σ) f s hs
    have hg : HasCircuitSize (n + 1) g (t + 1) :=
      ⟨C, hfan, hsize.trans ht, he⟩
    have shrunk := gate_elim n g b t hdep hc hg
    have lifted := relabel_size π _ _ shrunk
    have eq : (fun x : Fin (n + 1) → Bool => g (Fin.snoc (x ∘ π) b)) = fix f p b :=
      funext slice
    rwa [eq] at lifted
  have hs0 := child s (reduce s (by omega))
  have := child (s - 1) (reduce (s - 1) (by omega))
  omega

theorem two {n k : ℕ} {f : (Fin (n + 1) → Bool) → Bool} (p : Fin (n + 1))
    (hd : Depends f p) (hv : ∀ b, Varies (fix f p b))
    (child : ∀ b, Lower (fix f p b) k) : Lower f (k + 2) := by
  intro s hs
  obtain ⟨b, t, hts, ht⟩ := gate_elim_at n f p s hd hv hs
  have := child b t ht
  omega

theorem weaken {n k l : ℕ} {f : (Fin n → Bool) → Bool} (hk : k ≤ l)
    (h : Lower f l) : Lower f k :=
  fun s hs => hk.trans (h s hs)

theorem mapped {n m k : ℕ} {f : (Fin n → Bool) → Bool}
    {g : (Fin m → Bool) → Bool} (π : Fin n → Fin m)
    (he : ∀ x, f (x ∘ π) = g x) (h : Lower g k) : Lower f k := by
  intro s hs
  have hr := relabel_size π f s hs
  rw [funext he] at hr
  exact h s hr

theorem same {n k : ℕ} {f g : (Fin n → Bool) → Bool}
    (he : ∀ x, f x = g x) (h : Lower g k) : Lower f k := by
  rwa [funext he]

def edge {n : ℕ} (es : List (Fin n × Fin n)) (singles : List (Fin n))
    (x : Fin n → Bool) : Bool :=
  (singles.any x) || es.any (fun (a, b) => x a && x b)

section Exact

variable {X : Type}

def neg (a : X → Bool) : X → Bool := fun x => !a x

def conj (a b : X → Bool) : X → Bool := fun x => a x && b x

def disj (a b : X → Bool) : X → Bool := fun x => a x || b x

def choices (w : List (X → Bool)) : List (X → Bool) :=
  w.map neg ++ w.flatMap (fun a => w.flatMap (fun b => [conj a b, disj a b]))

/-- Exhaustive semantic search. The two constants are allowed for free, which only
strengthens a negative certificate for the original circuit model. -/
def reaches [DecidableEq (X → Bool)] (f : X → Bool) :
    ℕ → List (X → Bool) → Bool
  | 0, w => decide (f ∈ w)
  | k + 1, w => decide (f ∈ w) || (reaches f k w ||
      ((choices w).filter fun a => decide (a ∉ w)).any
        (fun a => reaches f k (a :: w)))

private def read (w : List (X → Bool)) (i : ℕ) : X → Bool := w.getD i (fun _ => false)

private def value (w : List (X → Bool)) (g : Gate) : X → Bool :=
  fun x => g.op.eval (g.inputs.map fun i => read w i x)

private theorem read_mem (w pool : List (X → Bool)) (h0 : (fun _ => false) ∈ pool)
    (hw : ∀ a ∈ w, a ∈ pool) (i : ℕ) : read w i ∈ pool := by
  by_cases hi : i < w.length
  · rw [read, List.getD_eq_getElem _ _ hi]
    exact hw _ (List.getElem_mem _)
  · rwa [read, List.getD_eq_default _ _ (by omega)]

private theorem value_mem (w pool : List (X → Bool)) (g : Gate)
    (hf : (fun _ => false) ∈ pool) (ht : (fun _ => true) ∈ pool)
    (hw : ∀ a ∈ w, a ∈ pool) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)
      ∧ g.inputs.length ≤ 2) : value w g ∈ pool ∨ value w g ∈ choices pool := by
  have hn (a : ℕ) : neg (read w a) ∈ choices pool := by
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, read_mem w pool hf hw a, rfl⟩)
  have hb (a b : ℕ) : conj (read w a) (read w b) ∈ choices pool ∧
      disj (read w a) (read w b) ∈ choices pool := by
    constructor <;> apply List.mem_append_right <;>
      exact List.mem_flatMap.mpr ⟨_, read_mem w pool hf hw a,
        List.mem_flatMap.mpr ⟨_, read_mem w pool hf hw b, by simp⟩⟩
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases op with _ | _ | _ | _ | _ <;> simp at hop
  all_goals
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · first | exact Or.inl ht | exact Or.inl hf
    · first
      | exact Or.inr (hn a)
      | left
        convert read_mem w pool hf hw a using 1
        funext x
        simp [value, GateOp.eval]
    · first
      | right
        convert (hb a b).1 using 1
        funext x
        simp [value, GateOp.eval, conj]
        done
      | right
        convert (hb a b).2 using 1
        funext x
        simp [value, GateOp.eval, disj]
        done
      | exact Or.inr (hn a)
    · simp at hlen

private theorem complete [DecidableEq (X → Bool)] (f : X → Bool) (o : ℕ)
    (gs : List Gate) (k : ℕ) (hlen : gs.length ≤ k)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)
      ∧ g.inputs.length ≤ 2) (w pool : List (X → Bool))
    (hf : (fun _ => false) ∈ pool) (ht : (fun _ => true) ∈ pool)
    (hw : ∀ a ∈ w, a ∈ pool)
    (he : read (gs.foldl (fun w g => w ++ [value w g]) w) o = f) :
    reaches f k pool = true := by
  induction gs generalizing w pool k with
  | nil =>
    have : f ∈ pool := he ▸ read_mem w pool hf hw o
    cases k <;> simp [reaches, this]
  | cons g gs ih =>
    cases k with
    | zero => simp at hlen
    | succ k =>
      have hg' := fun a ha => hg a (List.mem_cons_of_mem _ ha)
      have hk : gs.length ≤ k := by simpa using hlen
      have hs := value_mem w pool g hf ht hw (hg g (by simp))
      simp only [reaches, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.mem_filter]
      right
      by_cases hv : value w g ∈ pool
      · left
        apply ih k hk hg' (w ++ [value w g]) pool hf ht _ he
        intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        exact ha.elim (hw a) (fun h => h ▸ hv)
      · right
        refine ⟨value w g, ⟨hs.resolve_left hv, by simp [hv]⟩, ?_⟩
        apply ih k hk hg' (w ++ [value w g]) (value w g :: pool)
        · exact List.mem_cons_of_mem _ hf
        · exact List.mem_cons_of_mem _ ht
        · intro a ha
          simp only [List.mem_append, List.mem_singleton] at ha
          exact ha.elim (fun h => List.mem_cons_of_mem _ (hw _ h))
            (fun h => h ▸ List.mem_cons_self)
        · exact he

private theorem read_point (w : List (X → Bool)) (i : ℕ) (x : X) :
    read w i x = (w.map fun a => a x).getD i false := by
  by_cases hi : i < w.length
  · rw [read, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  · rw [read, List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by simp; omega)]

private theorem eval_point (gs : List Gate) (w : List (X → Bool)) (x : X) :
    (gs.foldl (fun w g => w ++ [value w g]) w).map (fun a => a x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun a => a x) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil,
      value, read_point]

def inputs (n : ℕ) : List ((Fin n → Bool) → Bool) :=
  List.ofFn (fun i x => x i)

def initial (n : ℕ) : List ((Fin n → Bool) → Bool) :=
  (fun _ => false) :: (fun _ => true) :: inputs n

theorem exactLower {n k : ℕ} {f : (Fin n → Bool) → Bool}
    (h : reaches f k (initial n) = false) : Lower f (k + 1) := by
  intro s hs
  by_contra hn
  obtain ⟨C, hf, hsz, he⟩ := hs
  have hl : C.gates.length ≤ k := by
    change C.gates.length ≤ s at hsz
    omega
  have hr := complete f C.output C.gates k hl hf (inputs n) (initial n)
    (by simp [initial]) (by simp [initial]) (by simp +contextual [initial])
  have eq : read (C.gates.foldl (fun w g => w ++ [value w g]) (inputs n)) C.output = f := by
    funext x
    rw [read_point, eval_point]
    have hm : (inputs n).map (fun a => a x) = List.ofFn x := by
      simp [inputs, List.map_ofFn, Function.comp_def]
    rw [hm]
    exact he x
  rw [hr eq] at h
  cases h
end Exact

end PEqualNP.C4Lower
