import PEqualNP.MetaComplexity.Helpers.EdgeFnExt
import PEqualNP.MetaComplexity.Helpers.EdgeFnExch
import PEqualNP.MetaComplexity.Helpers.EdgeFnLift
import PEqualNP.MetaComplexity.Helpers.EdgeFnXMove
import PEqualNP.MetaComplexity.Helpers.EdgeFnAnd
import PEqualNP.MetaComplexity.Helpers.EdgeFnWin
import PEqualNP.MetaComplexity.Helpers.EdgeFnTwo
import PEqualNP.MetaComplexity.Helpers.EdgeFnFront

namespace PEqualNP.C4Lower

open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.EdgeFn

/-- A deep restriction saves three gates at false or four gates at true. The
certificate supplies the semantic hypotheses and lower bounds for every candidate child. -/
theorem deep {n k : ℕ} {f : (Fin (n + 1) → Bool) → Bool}
    (D : Finset (Fin (n + 1))) (hd : DeepHyp f D) (hne : D.Nonempty)
    (falseChild : ∀ p ∈ D, ∀ t,
      HasCircuitSize (n + 1) (fun x => f (Function.update x p false)) t → k - 3 ≤ t)
    (trueChild : ∀ p ∈ D, ∀ t,
      HasCircuitSize (n + 1) (fun x => f (Function.update x p true)) t → k - 4 ≤ t) :
    ∀ s, HasCircuitSize (n + 1) f s → k ≤ s := by
  intro s hs
  have hstep : StmtML :=
    stmtML stmtAnd (stmtExt stmtLift stmtXMove stmtFront stmtWin (stmtTwo stmtExch stmtWin))
  obtain ⟨p, hp, ⟨t, hts, ht⟩ | ⟨t, hts, ht⟩⟩ := hstep n f D s hd hne hs
  · have := falseChild p hp t ht
    omega
  · have := trueChild p hp t ht
    omega

end PEqualNP.C4Lower
