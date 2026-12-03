# Lean 4 Proof-Engine Templates Catalog (`templates/lean/`)

All 14 verified Lean 4 proof-engine templates used in production to generate `< 512 KiB`, kernel-checked (`decide +kernel`) proofs for `pequalnp.com`. Instead of writing Lean proofs from zero for each theorem, pair the matching template with a fast C/C++20 search binary that emits only the compact witness and certificate DAG.

| Template | Size | Theorem Family / Mechanism |
|---|---:|---|
| `lowu_engine.lean` | 233 KB | 6-input `HasCircuitSize 6` — LowU + Markov-1/2 certificate kernel (`lowu_gen.c`) |
| `v6front_head.lean` | 108 KB | 6-input `HasCircuitSize 6` (`k=12..14`) — ExactFront chunked-BFS certifier (`v6front.cpp`) |
| `foud6_head.lean` | 228 KB | 6×6 circuits (`≤1 NOT`, `≤2 NOT`, unrestricted) — rectangular-submatrix bitLane DAG (`foud6.cpp`) |
| `foud6nb_head.lean` | 293 KB | 6×6 `≤1 NOT` — exact `noptNB` + root-splitting (`foud6nb.cpp`) |
| `foud6split_head.lean` | 247 KB | 6×6 (`≤1`, `≤2`, unrestricted NOT) — `rootFree_split` cascade (`foud6split.cpp`) |
| `foudress_ref.lean` | 319 KB | 6×6 reference proof template (full unrestricted/restricted NOT structure) |
| `six1not_ge_head.lean` | 124 KB | 6×6 `≤1 NOT` — Bellman GE dynamic-programming certificate (`ge_nopt.cpp`) |
| `six1not_ref.lean` | 112 KB | 6×6 `≤1 NOT` — compact reference template |
| `six1not_ebyrwa_ref.lean` | 242 KB | 6×6 `≤1 NOT` — alternative reference lineage |
| `six_livel.lean` | 267 KB | 6×6 monotone one-active-row-and-column (`LiveL+gkey` DAG, `six_livel.cpp`) |
| `one_livel.lean` | 230 KB | 5×5 one-active-row-and-column (`LiveL+gkey` `k=2..12`, `one_livel.cpp`) |
| `onerow_live.lean` | 97 KB | 5×5 one-active-row-and-column compact live template (`minc.cpp` / `twolit`) |
| `oneside_p4.lean` | 36 KB | One-a-side bipartite graph AND/OR lower bounds via induced P4 |
| `andcount.lean` | 9 KB | Partial-function AND-gate lower bounds via maximum independent set |
- `c4eng.lean`: Ten-vertex C4-free fan-in-two AND/OR/NOT circuit lower-bound search engine (`c4eng`, N <= 16)
- `c4lb.lean`: C4-free circuit gate-elimination lower-bound kernel
- `c4lb_deep.lean`: C4-free deep leaf-search gate-elimination kernel
- `mis8cube.lean`: Bijective hypercube-3 all-active obstruction (`refute_of_mis8_cube`) for `|MIS(G)| = 8`, `C.size <= 3` (`mis8cube`, 14s Lean RC=0)
- `miskill_ref_head.lean`: Generic `two_deg3_kill` obstruction + certificate header for `|MIS(G)| <= 8`, `k <= 3` (`miskill`, ~21s Lean RC=0)
- `misref.lean`: Pigeonhole obstruction `|MIS(G)| > 2^C.size` for eight-vertex MIS refutation (`misref8`)
- `misrup_ref.lean`: RUP-in-Lean packed LRAT proof checker header for `|MIS(G)| <= 8`, `k <= 3` (`misrup`, <512 KB, ~31s Lean RC=0)
- `twonot_ref.lean`: Four-point monotone-chain obstruction (`two_not_floor`) for `>= 2` NOT gates (`twonot`)
