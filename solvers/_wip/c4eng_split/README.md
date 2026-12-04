# c4eng_split (WIP, not verified)
Shipping's 2026-12-03 evening rewrite of `c4eng` that splits the proof so Ten-vertex C4-free "needs at least N gates" with N >= 17 fits in Lean memory.
Lean on 2026-12-04 (direct `lean -j 1 -M 6000`): L-meta-136808 (N=18) RC=134 after 197 s at 6.7 GB peak; L-meta-136860 (N=19) RC=134 after 39 s at 6.0 GB. The split does not yet get under the memory cap. The verified `solvers/c4eng` (N <= 16) is unchanged.
