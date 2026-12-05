# Solvers: what each one proves, how, and what it costs

Every solver lives in `solvers/<name>/` and follows one contract: `python3 solve.py <row.json> <out_dir>` writes one `.lean` file and prints `OK <path> [k=<k>]`, or exits non-zero. `solver.json` holds the regex that picks the units it handles, the build command for its native engine, its timeout and its priority.

## How to read the numbers

- **Production** columns come from a private pipeline running these same generators on an Apple M4 Mac mini (16 GB) from 2026-11-30 13:49 to 2026-12-03 01:56 (Mexico City time). The sources are its `famfeed.log` (generation) and `ahead.log` (Lean check before submit).
  - **gen ok / fail** counts attempts. A failure can be a timeout under load, a unit the method does not reach, or a unit that is false (a "prove" unit whose minimum is above the bound), so a high failure count is not always a bug.
  - **gen** times are median / p90 seconds.
  - **Lean check** is the median / p90 seconds of `tools/pnp.sh check`, with up to 4 checks in parallel on the same machine.
  - **sent** counts PRs submitted from that machine only.
- **Isolated** numbers come from `./zama test-solver <name> --row tests/fixtures/sample_<name>.json` on an idle M4, one Lean process at a time (2026-12-03).
- A blank cell means it was not measured.

| Solver | gen ok / fail | gen (s) | Lean check (s) | sent | Isolated Lean (s) |
|---|---|---|---|---|---|
| `value6` | 694 / 1843 | 3 / 16 | 19 / 78 | 58 | |
| `value7` | 63 / 92 (+ slow pass) | 38 / 81 | 34 / 45 | 59 | |
| `sixub` | 134 / 0 | 1 / 2 | 11 / 26 | 5 | |
| `inc7` | 109 / 154 (+ slow pass) | 30 / 417 | 11 / 38 | 93 | |
| `onerow` | 68 / 432 | 1 / 3 | 17 / 23 | 49 | |
| `onerowl` | 17 / 109 | 7 / 12 | 61 / 124 | 11 | |
| `sixrow` | 9 / 512 | 2 / 3 | 29 / 223 | 7 | |
| `sixl` | 55 / 336 | 13 / 23 | 54 / 71 | 4 | |
| `foud6` (one NOT) | 13 / 389 | 3 / 11 | 49 / 83 | 2 | |
| `foud6` (two NOTs) | 99 / 27 | 4 / 11 | | 0 | |
| `foud6` (any NOT) | 54 / 122 | 3 / 11 | 79 | 1 | |
| `foud6lb` | 8 / 0 | 4 / 10 | 249 | 1 | |
| `foud6ub` | 0 / 93 (before the cache) | | | 0 | 30.0 |
| `mono6lb` | 5 / 0 | 1 / 1 | 40 / 72 | 5 | 46.6 |
| `side5` | 7 / 6 | 9 / 57 | 3 | 1 | 12.0 |
| `onenot8` | 514 / 52 | 14 / 168 | 70 / 128 | 267 | |
| `t2b` | 80 / 92 | 11 / 49 | 49 / 163 | 48 | |
| `notcover6` | 485 / 1 | 1 / 1 | 8 / 20 | 218 | |
| `cover6` | 296 / 80 | 1 / 1 | | 0 | |
| `twolit` | 11 / 0 | 1 / 1 | 43 / 52 | 2 | |
| `andcount` | 3 / 3 | 1 / 1 | | 0 | |
| `hull` | 0 / 78 | | | 0 | |
| `oneside` | | | | | |
| `findc55` | 1 / 0 | 0.6 | | 0 | 3 |
| `findc6` | 1 / 0 | 0.3 | | 0 | 4 |
| `six6ub` | 1 / 0 | 0.02 | | 0 | 11 |
| `refutec6` | 2 / 0 (rows derived from a real table) | 0.04-0.4 | | 0 | 16-18 |

`value6` also has a reproducible benchmark: `make bench` solves 10 fixed units in 12.0 s against 501.1 s (0 of 10) for the SAT baseline.

## Exact circuit size ("needs exactly VALUE gates")

A value unit asks for the minimum number of fan-in-two AND/OR/NOT gates. A proof has two halves: a circuit with k gates (upper bound), and a certificate that no circuit with k-1 gates exists (lower bound). Every value solver finds the circuit by search, then emits a lower-bound certificate the Lean kernel can replay.

### `value6`: six-input functions
- **Units:** "The six-input function with table T has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller."
- **Method:**
  1. It computes the lower bound first with `lowu_gen.c` (LowU plus Markov-style NOT counting, 0.01-0.08 s). It then asks the multithreaded CGP `cgp6_fast` for a circuit at exactly that size. Going lower-bound first means the search targets one size instead of descending.
  2. For k=12..14 it falls back to `v6front`, a chunked breadth-first certifier (at most 600 states).
  3. Last comes a `cgp6` descent with a slice-cut certificate.
- **Templates:** `ref/lowu_engine.lean`, `ref/v6front_head.lean`, `ref/V_meta_9946__k10.lean`.

### `value7`: seven-input functions
- **Units:** "The 7-input function with table T has an AND/OR/NOT circuit ... at most VALUE gates." About 99.5% of that wave was monotone.
- **Method:** native `u128` CGP (`cgp7.c`) for the circuit. The lower bound is a cut proof in the direct seven-input form of a public merged proof (willakone, PR for L-meta-117399).
  - Its oracle is compiled to native code with `lean -c`: under 1 s per query, against 30 s and stack overflows with `lean --run`.
  - Lemmas are chosen greedily at depths 3, 2 and 1 over the 64 most used points, and heavy root pieces are split by measured cost.
- **Templates:** `ref/willakone-117399.lean`, `orc/WR.lean`, `orc/w7/*.lean` (precompiled oracle pieces).

### `onerow` and `onerowl`: 5x5 tables on one active row and column
- **Units:** "On one active row and one active column, table T needs exactly VALUE ..." (10 one-hot inputs: 5 rows and 5 columns).
- **`onerow`:** exact minimum from the native search `minc`, with the certificate shape of a public proof (koolkao, PR 132980, Apache-2.0). Template: `onerow_live.lean`.
- **`onerowl`:** k=2..12 through a LiveL + gkey + rectangle-grade kernel and the native `one_livel`, for units where `onerow`'s certificate grows too large. Template: `one_livel.lean`.

### `sixrow` and `sixl`: 6x6 monotone tables on one active row and column
- **Units:** "Six-by-six table T on one active row and one active column needs exactly VALUE ..." (12 inputs, AND/OR only).
- **`sixrow`:** projects the 6x6 table onto a smaller RxC table by dropping forced inputs (`minc6p`), then proves the bound with a BST DAG over the small projected space. It is fast when the projection is tight; most failures are units where it is not.
- **`sixl`:** a bottom-up DAG over rectangular submatrices (LiveL + gkey + `imp_of_chk`, native `six_livel`): a lower bound on a submatrix lifts to the whole table. Template: `six_livel.lean`.

### `foud6`: 6x6 tables with NOT gates
- **Units:** "Six-by-six table T needs exactly VALUE AND/OR/NOT gates ... on one active row and column", with at most one NOT, at most two, or unrestricted.
- **Method:** the same submatrix DAG idea with lanes that carry proved sub-bounds into the parent search (`foud6`). Two variants cover the cases the base engine cannot: `foud6nb` (no-bracket) and `foud6split` (split roots).
- **Templates:** `foud6_head.lean`, `foud6nb_head.lean`, `foud6split_head.lean`.
- **Limit:** values 14-16 are out of reach. Refuting K=13 costs 86k-509k kernel search nodes per table, at about 1 MB of Lean memory per node. See `docs/FOUD6_FRONTIER.md`.

## Lower and upper bounds on their own (child units)

When the desk splits a hard value unit, it posts the two halves as separate units. Each half is much cheaper than the exact value.

### `foud6lb`
- **Units:** "Prove a L-gate lower bound for six-by-six table T with unrestricted NOT gates | with at most one NOT gate."
- **Method:** `foud6` in lower-bound-only mode (`FOUD6_LB=L`): it builds the refutation DAG for size L-1 and emits no circuit.
  - Heavy kernel checks are split into chunks of at most 2,000 nodes, since Lean memory grows with nodes per declaration.
  - The search never counts NOT gates, so one certificate serves both variants.
- **Template:** `templates/foud6_head.lean`.

### `mono6lb`
- **Units:** "Prove a N-gate lower bound for six-by-six table T with monotone AND/OR gates."
- **Method:** the lower-bound half of `sixl` (`mono6lb` is a fork of `six_livel` that targets N instead of a CGP upper bound). Generation takes under 0.2 s.
- **Template:** `templates/six_livel.lean`.

### `foud6ub`
- **Units:** "Find a circuit of at most K gates for six-by-six table T with at most one NOT gate | unrestricted NOT gates | monotone AND/OR gates."
- **Method:**
  1. Look up `cert6/`, 273 precomputed tables: 98 unrestricted-NOT, 115 one-NOT, 42 six-input, 10 five-by-five, 8 seven-input. A hit takes 0.00 s.
  2. If the cache proves a lower bound of at least K, the unit is impossible and the solver stops without searching.
  3. Otherwise it runs CGP (`cgp6_1not`, `cgp6_anynot`), or kissat for the monotone case. CGP solved these in about 10 s, where SAT solved 0 of 9.
  4. The 36 table points are checked in Python, and the proof is the circuit plus `decide`.

### `sixub`
- **Units:** "Six-input truth table T has an AND/OR/NOT circuit with at most K gates."
- **Method:** `cgp6_fast` from `value6` finds the circuit, and the proof is a 15-line evaluation check.

### `side5`
- **Units:** "Side-five table T: an | no AND/OR/NOT circuit of at most N gates, fan-in two, earlier wires ..." These come as twin pairs.
- **Method:** the exact minimum from `minc` (the `onerow` engine, the same 10 one-hot inputs), then the witness plus `decide`. A "prove" unit whose minimum is above N is false, so the solver fails it and never sends it.

## Monotone functions and graphs

### `inc7`
- **Units:** "Increasing seven-input function with table T: each fan-in-two AND/OR/NOT circuit ...".
- **Method:** a monotone CGP circuit plus the kids search of a public proof (koolkao, PR 117983), run as native code compiled from Lean. Gate elimination shrinks the search first.
- **Templates:** `kool/KO.lean`, `kool/core_raw.lean`, `ref/koolkao-117983.lean`, `ref/ksandhu-118945.lean`.

### `t2b`
- **Units:** "Table T: for the monotone six-input f with table ...", proved.
- **Method:** `vendor/gen_t2.py`. `sa6_dec` (simulated annealing over monotone circuits, several seeds in parallel) finds the witness circuit, `v4_gen` certifies it, and `gen_dir3`/`leansearch` emit the Lean proof. `sa6_dec` is heavy-tailed: a unit can take longer than the timeout on one seed and seconds on another.

### `onenot8`
- **Units:** "At fan-in two, one NOT gate saves nothing on edges ..." (8-vertex edge functions).
- **Method:** a kissat witness search plus a certificate in the shape of a merged proof (L-meta-51800). The generator is in `vendor/` (`on8s/gen.py` drives `witness.py` and `make.py`, with the merged references in `on8s/refs`); set `ON8_AIR=user@host` to run the witness search on a second Mac. Measured 2026-12-03 on L-meta-59943: with the witness search on a second Mac the private pipeline produced the proof in 277 s; this vendored copy, searching locally only, found no witness within its 284 s budget. Proofs with M=15 need about 15 GB to check, so run one at a time.

### `twolit`
- **Units:** "It is false that: The two-lit function of the graph H on N points with mask M on shared wires ..."
- **Method:** a live-wire-set search certificate (`onerow_live.lean`, koolkao, Apache-2.0).

### `oneside`
- **Units:** "It is false that: One-a-side promise: the a by b bipartite graph ... at most k gates."
- **Method:** a generic lemma plus the instance data. When the graph has an induced path on four vertices, the lemma bounds the circuit size from below by the number of essential vertices. Template: `oneside_p4.lean` (from a public proof by s66lem). The solver skips units where the argument does not reach k.

### `andcount`
- **Units:** "Partial-function AND count of the graph on N vertices with edges ...: every circuit has at least k gates."
- **Method:** a circuit with C AND gates separates at most 2^C maximal independent sets, so |MIS(G)| > 2^(k-1) gives the bound. The generic lemma is `andcount.lean`, and the exact MIS set is checked by `decide`.

## Eight-vertex MIS & NOT-gate refuters (2026-12-03 wave)

### `misref8`
- **Units:** "Eight-vertex <edges>: MIS partial function needs more than k monotone ANDs" (refute).
- **Method:** pigeonhole obstruction (`|MIS(G)| > 2^k`) via `templates/misref.lean` + exact MIS finset checked by `decide`. Verified on 183 PRs (`5,623 pts`) on 2026-12-03.

### `mis8cube`
- **Units:** "Eight-vertex <edges>: MIS partial function needs more than 3 monotone ANDs" (refute, `|MIS(G)| = 8`).
- **Method:** bijective hypercube-3 all-active obstruction (`refute_of_mis8_cube`, `templates/mis8cube.lean`). `active_flip_inactive` proves every gate is active on every MIS, reducing refutation to 840 canonical hypercube-3 labelings checked via Horner `bvMask` + `noCubeCover` (`decide +kernel`, ~14 s Lean RC=0, 0 warnings). Unlocks 100% (386/386) of `|MIS| = 8` refute units; verified on 184 PRs (`~5,850 pts`) on 2026-12-03.

### `miskill`
- **Units:** "Eight-vertex <edges>: MIS partial function needs more than 3 monotone ANDs" (refute, `|MIS(G)| <= 8`).
- **Method:** generic `two_deg3_kill` obstruction + certificate (`templates/miskill_ref_head.lean`, ~38 KB). Verified on `L-meta-137275` (Lean RC=0 in 21 s).

### `misrup`
- **Units:** "Eight-vertex <edges>: MIS partial function needs more than 3 monotone ANDs" (refute, `|MIS(G)| <= 8`, fallback when `misref8`/`mis8cube`/`miskill` do not apply).
- **Method:** row core + `cadical` LRAT proof trimmed from the empty clause + packed RUP-in-Lean trace (`templates/misrup_ref.lean`, <512 KB preflight cap). Verified on `L-meta-137093` (417 KB, Lean RC=0 in 31 s).

### `misub`
- **Units:** "Eight-vertex <edges>: MIS partial function has a monotone circuit with at most k ANDs" (prove).
- **Method:** `kissat` SAT encoding emitting a monotone circuit witness. Note: `k = 3` was 200/200 UNSAT on the 2026-12-03 board (meaning the refute twins are true).

### `twonot`
- **Units:** "Six-input table T requires at least two NOT gates".
- **Method:** four-point monotone-chain obstruction (`two_not_floor`, `templates/twonot_ref.lean`).

### `c4eng`
- **Units:** "Ten-vertex C4-free <edges>: fan-in-two AND/OR/NOT circuit needs at least N gates" (prove, `N <= 16`).
- **Method:** `Sol`/`Live` gate-elimination search engine (`templates/c4eng.lean`). Verified on `L-meta-136112` (`N = 16`, Lean RC=0 in 147 s).

## Set and cover problems

### `cover6`
- **Units:** "Six-bit table with low word L and high word H has an exact cover by at most K axis-aligned subcubes."
- **Method:** prime implicants of the 64-bit table, then an exact minimum cover by branch and bound, re-verified and emitted as a witness set with `decide +kernel`.

### `notcover6`
- **Units:** "It is false that: Six-bit table ... has an exact cover by at most K ..." (the refute twin).
- **Method:** pigeonhole. K+1 points of the table, where every pair's spanning subcube also contains a point outside the table, so no cube of a cover holds two of them. The solver skips units where the largest such clique has size K, below the minimum cover.

### `hull`
- **Units:** "Relation R on n classes: the 0/1 points of its hull modulo k are (not) exactly the relation."
- **Method:** decide the claim over Z_k.
  - **True:** a few affine functionals vanish on the relation and separate every other point.
  - **False:** one outside point together with its affine combination.
- **Status:** 0 of 78 production attempts produced a proof (UNKNOWN why).

## Adding a solver

`./zama inspect <unit>` fetches the row and up to two public proofs for the wave. `./zama new-solver <name> --row <row.json>` scaffolds the plugin. `./zama test-solver <name> --row <fixture>` runs the full gate: match, generate, prelint, statement and import check, Lean. Most solvers here started from the shape of a public merged proof (cited above); credit the source in the docstring.

## Ported 2026-12-04 from Shipping's 2026-12-03 work

Isolated Lean numbers were measured with direct `lean -j 1 -M 6000` on a 16 GB MacBook Air (peak 2.4-3.6 GB). The full day is in `docs/SHIPPING_2026-12-03.md`.

### `findc55`: "Find a circuit of at most N gates for five-by-five table T" (wave b2e74468a5)
Fast path `vendor/ra/cgp_one` (multi-threaded 25-bit CGP); exact path `vendor/sat25.py`, a pure-segment Kissat portfolio (row segment, column segment, mixed segment, all splits in parallel). Every witness is re-checked on all 25 points before Lean. Fixture L-meta-139297 (N=13): generated in 0.6 s, Lean RC=0 in 3 s.

### `findc6`: "Find a circuit of at most N gates for six-input table T" (wave ff3125fd8c)
Fast path `vendor/ra/cgp6_fast`; exact path `vendor/optgen_sat.py` (Kissat exact synthesis). Emits the `ReplayCol` proof form when the row imports it, because Zama's statement gate rejects a proof body that mentions `FanInTwo`. Fixture L-meta-132541 (older "has an AND/OR/NOT circuit" title, same statement): 0.3 s, Lean RC=0 in 4 s.

### `six6ub`: six-input upper bounds (wave 02a49509f4)
Same titles as `sixub`, but `sixub`'s proof fails the statement gate (`FanInTwo` in the body); `six6ub` emits `hasCircuitSize_of_colReplay` and runs first (priority 10). Fixture L-meta-132541: 0.02 s, Lean RC=0 in 11 s.

### `refutec6`: six-input refutations and lower bounds
Covers `¬ HasCircuitSize 6 ... N` and the prove-form twin `∀ t, HasCircuitSize 6 ... t → V ≤ t`. Fast path `ra/lowu_gen` with a Markov 1/2 chain (0.03 s); exact path `ra/v6front`, a chunked-BFS exact-front certifier (0.15-0.8 s) for k=12..15 and monotone tables. No real refute row was on disk, so both forms were checked on rows built from the real table of L-meta-126643: Lean RC=0 in 16 s and 18 s, about 255 KB each. No fixture is committed until a real row exists.

### Not verified: `solvers/_wip/`
`c4eng_split` (N>=17 split: Lean aborted at 6.0-6.7 GB on N=18 and N=19), `misrup_v2` (Lean `rewrite` failure on two rows outside its normal domain), `foud6split`, `foud6nb`, `foud6_anynot_split` (prove K=12-13 on value-14/15 rows, find no witness), `mod4hull` (no real row). Each folder's README has the exact failure. Nothing in `_wip/` is loaded by the registry.

## Parity with Shipping (checked 2026-12-05)

Shipping, the private pipeline these solvers came from, schedules 40 families. Every family title was matched against
53,769 unit titles seen on the board and the `match_regex` of each Zama solver.

- **Covered:** 38 of 40, including the two fixed in 1.6.0. `notcover6` now matches the newer title "Six-bit table ...
  is not the union of at most K possibly overlapping axis-aligned subcubes" (381 seen titles; L-lib-6298: proof in
  0.04 s, Lean 9.3 s on the Air). `foud6ub` now covers the monotone one-row/one-column variant with
  `ra/cgp6_mono` (L-meta-135796: 19 gates in 0.02 s, Lean 3.0 s). Both rows are in `tests/fixtures/`.
- **Scheduling variants, not separate solvers:** `value7slow`, `inc7slow`, `sixrowl_hi`, `foud6_2not`, `foud6_anynot`,
  `foud6_anynot_hi`, `foud6nb` and `foud6_anynot_split` are Shipping configs (time caps, NOT limits, worker counts) on
  generators Zama already has as `value7`, `inc7`, `sixl` and `foud6`. The `foud6` HARD lanes were stopped in Shipping
  on 2026-12-03: the Lean kernel cost per refutation node is the wall (see `FOUD6_FRONTIER.md`).
- **Not covered, same status as in Shipping:** `mod4hull` (in `_wip/`, no real row was ever fetched, so it never ran
  in either) and `child6lb` (a `refutec6` config whose titles never appeared on the board).
