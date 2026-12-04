# misrup_v2 (WIP, not verified)
Shipping's 2026-12-03 evening rewrite of `misrup` (pure local cadical, no second machine).
Lean on 2026-12-04: L-meta-138785 RC=1 and L-meta-137825 RC=1, both `Tactic rewrite failed: Did not find an occurrence of the pattern` at line 335 (137825 also a kernel `decide` failure at line 962). Both rows have |MIS| > 8 and needed MISRUP_ALL=1 MISRUP_FORCE=1, so they are outside the solver's normal domain; no |MIS| <= 8 row was available. The verified `solvers/misrup` is unchanged.
