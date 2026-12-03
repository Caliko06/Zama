# foud6 frontier: K >= 14

Open research notes for the `foud6` families (6x6 one-active-row-and-column tables, VALUE >= 15).

### Measured 2026-12-03
- Merged proofs of the one-NOT family stop at k=14 (67 of 226); 152 of the 154 open units have vmax >= 15.
- `L-meta-124973`: refuting K=13 takes 1,640 nodes, refuting K=14 takes 141,873,823 nodes (189 s native, `CELL_FULL K=14 L=32 ab=0`): replaying that in the Lean kernel is out of reach, so more budget cannot close it. A CGP witness at k=15 exists, so the value is 15 (native evidence, not yet a Lean proof).
- Untested lead: split on the position of the single NOT (one monotone sub-circuit negated), so each piece is a monotone lower bound as small as the K=13 refutation.

### Established Empirical Facts (2026-12-02)
- **Target wave:** `"Six-by-six table T needs exactly VALUE AND/OR/NOT gates of fan-in at most two, each reading earlier wires, on one active row and column"` (unrestricted NOTs, `L-meta-125*`, `value_max = 15..16`, 135–162 pts/unit, ~300 open units).
- **Global status on `open-goat/pequalnp-proofs`:** `gh pr list --state merged --search L-meta-125` shows **0 merged PRs with `k >= 15`** across the entire fleet (every rival PR — `devtrf` #141413, `uwe-schwarz` #142170, `bigdog69-lab` #143451, `KasuganoLove` #145751 — is `k <= 14`, i.e., `K <= 13`).
- **Case study `L-meta-125493` (`T = 19041966279`, `value_max = 16`):**
  - Row `r3 = 111111` (all-ones); `r4 = 011101` and `r5 = 100010` are exact complements (`~(c0|c4)` vs `c0|c4`).
  - **LB `K = 13` (`VALUE >= 14`):** proved by `foud6` in **3.55s** (`0` nodes at `CELL_FULL`, using 4 `5x6`/`6x5` submatrices of `K = 12`).
  - **UB `VALUE <= 16`:** `minc6p` on `~T = 49677510456` (where `r3 = 000000`) finds a 15-gate monotone circuit -> `+ 1 NOT` = 16 gates for `T`.
  - **Witness `k <= 15` search:** `kissat` (90s), `cadical` (35s), `foud6` `extract_witness_nopt` (1.5M nodes), 8-thread C++20 `uint64_t` SA-CGP on `T`, `~T`, and `5x6` (`MASK_NO_R3`) all reached `best_dist = 1` (29/30 on `5x6 k=14`), 0 circuits for `k <= 15`.
  - **Exact bottleneck of `foud6` at `K = 14`:** At `CELL_FULL K = 14 L = 32`, **104 root masks** (`cnt = 10, 11, 12`) pass `hasGuard + ncuts`, and nearly all exceed `100,000` nodes (`> 10^7` total `noptF` nodes — impossible for Lean `decide +kernel` within 240s / 512 KiB). Even `MASK_NO_R3` (`5x6`) at `K = 13` exceeded `4M` nodes.

### Concrete Research Directions to Unlock the Entire Wave (Stage + Bulk Flush)
1. **Frontier / Level-by-Level Compression + Bytecode Certificates (Highest leverage):**
   - Study `s66lem` PR #143432 (`L-meta-127280`, `k=14`, `HasCircuitSize 6`) and `asimfish`/`davidmacro` PR #144466 / #142829: BitVec64 `Live` relation with `levelStep_fast` + `dH`/`dS` hex-encoded state tables (~4,012 lines at `k=14`).
   - Adapt the `Live` + frontier-dedup representation to 36-bit one-active-row-and-column (`BitVec 36`, 12 inputs) so repeated `(target, avail, k)` states collapse instead of blowing up `noptF`'s tree search.
2. **Cut-Floor (`CutSpec` + `AliasTree` + `expand_refute`):**
   - Study `devtrf` PR #141413 (`L-meta-125257`, `k=14`, unrestricted NOTs) and `KasuganoLove` PR #145751 (`RootProjection`).
   - Partition the 104 root masks by `x_3` / high-degree wires and check whether `AliasTree` + `CutSpec` tightens `s=11` (`5x6`) to `K = 13` (which would immediately collapse `CELL_FULL K = 14` to `0` nodes!).
3. **Fast 15-gate Witness Finder (SAT with symmetry breaking):**
   - Add lexicographic gate-ordering + fanout >= 1 + forbidden duplicate truth-table clauses to the CNF encoder, or use `cadical` incremental assumptions, to determine exact `k ∈ {14, 15, 16}` on any `vmax=15..16` unit in seconds before attempting the LB.
