# Field notes: what we measured running a pequalnp.com shipping pipeline

Lessons from running a private pipeline (the same method as Zama) from 2026-11-28 to 2026-12-03 on an Apple M4 Mac mini (16 GB) plus a MacBook Air. Each note says what was measured and what to do about it. Numbers are dated: the desk and the rival fleet change fast.

## Desk, leases and merges

- **Leased PRs merge fast; unleased PRs wait hours.** On 2026-11-30 our leased PRs merged 12-15 min after creation. Unleased PRs wait for the landers' in-order walk, which was moving about 1.4k PR numbers per hour and was about 25k numbers behind us. Of 587 unleased open PRs, 134 were on units someone else had already merged. Speed comes from leased submits; unleased shipping mostly adds duplicates to a queue.
- **Twin units.** Table units come as twin pairs with adjacent ids: an "exists a circuit of at most k" unit and a "no circuit" unit, same table and k. The negation can only be leased after its positive twin closes (`twin_primary_open`). The open "no circuit" twins we checked with kissat were false in every case (20 side-five, 7 side-six), so do not spend Lean on them before a SAT solver says UNSAT.
- **Never skip `tools/pnp.sh check`.** Ship as soon as the file is green, but always through the check; PRs sent past a failed check get closed.
- **Reserved waves** (`reason=reserved`) are leased to nobody. Some are published by an author who ships them himself within 35-45 min, with hand-written rules for that specific table (2026-12-03 "masked board" waves). Measure one unit before building a generator for them.

## When the race happens

- On 2026-11-30 the rival fleet opened 1.2k-3.6k PRs per hour at 07:00-12:00 UTC, while daytime totals were about 80 per hour. Everything must restart by itself after a reboot (launchd `RunAtLoad` + `KeepAlive`, or systemd); a pipeline that needs a human to start it misses the race.

## Lean kernel costs

- **One heavy Lean check at a time on a 16 GB machine.** Thirteen parallel `lake env lean` runs swapped a Mac mini to 18.5 GB and froze it for 40+ min. `onenot8` proofs with M=15 need about 15 GB each.
- **`decide +kernel` over a search tree costs about 1-1.4 MB of RAM per search node per declaration**, at roughly 1k nodes/s; memory resets between declarations. Keep every kernel check under about 2,000 nodes and split bigger ones into chunks (`solvers/foud6lb`, `FOUD6_CHUNK=2000`). Only one level of child expansion per chunk worked for us.
- A single list literal checked in one `decide` does not split by itself: an 11,487-number trace in one `decide` used 14.3 GB. Splitting it needs a composition lemma in the template, not a shorter file.
- The prelint rejects a global `set_option`; write `set_option maxRecDepth 100000 in` before each declaration.
- Cap every manual Lean or solver test (`timeout 300`, background priority) so it cannot starve the checks that ship.

## The 6x6 one-active-row-and-column families (`foud6*`)

- Exact values 14-16 ("needs exactly VALUE gates", HARD) were not reachable with the submatrix DAG: refuting K=13 took 86k-509k kernel nodes per table, and a 342k-node one died at 7 GB, 13.3 GB and after 774 s even when split. See `docs/FOUD6_FRONTIER.md`.
- The desk then split those tables into child units, which are cheap: lower bounds (`solvers/foud6lb`, `solvers/mono6lb`) and upper bounds (`solvers/foud6ub`). Lean checks took 24-282 s.
- **Cache certificates across waves.** `solvers/foud6ub/cert6/` holds 273 precomputed tables (98 unrestricted NOT, 115 one NOT, 42 six-input, 10 five-by-five, 8 seven-input) with their witness and/or lower bound. A cache hit takes 0.00 s, and a proved lower bound rules out "at most K" units with K below it without any search.
- For 6x6 witnesses, CGP beat SAT: SAT solved 0 of 9, CGP (`cgp6_1not`, `cgp6_anynot`) about 10 s each.
- The lower-bound search never counts NOT gates, so a one-NOT lower-bound certificate is also valid for unrestricted-NOT units.

## Dead ends (retry only with a new representation)

- `clb` mask+complement monotone units: CGP 2x20 s and kissat 1,200-1,500 s with symmetry breaking stayed UNKNOWN.
- Seven-input values: the old elimination route only works when an elimination is tight. The direct seven-input route with a native-compiled oracle (`lean -c`, under 1 s per query vs 30 s with `lean --run`) is what worked.
- `Rectangles` (`PG(2,4)` 21x21, 168 hyperovals, `K = 14`): converged to `best_uncov = 2` across 210M WalkSAT moves and hyperoval SA.
- `Edge function` `L-meta-9755` (10v/14e, `<= 18` gates): 20 gates monotone by hand; 1.52B CGP iters plateaued at `err = 8/1024`; CEGAR-SAT timed out at round 2.
- `Ten-vertex C4-free` refute twins (`K = |E| + |VC| - 1`): 0/30 across random + star-seeded CGP; `prove` (`solvers/c4eng`) is the true side.
- `foud6_anynot` `vmax >= 15`: `ra/cgp6_anynot` finds `k = 14` witnesses, but `ra/foud6` bitLane DAG hits `CELL_FULL K=13 L=32 ab=1` even at 8M nodes (21 s); needs `LiveL`/`notBudget` representation (`foud6nb`).
- `misub` `k = 3`: 200/200 UNSAT (the refute twins are true; `misref8`, `mis8cube`, `miskill`, and `misrup` cover them).

## Lean direct invocation & GitHub API limits (measured 2026-12-03)

- **Skip `lake env` per verification:** `lake env lean` keeps a ~689 MB `lake` process resident and adds ~14 s startup overhead on Mini (`17.6 s -> 3.66 s` direct `lean -j 1`, and `1.02-1.6 s` warm on Air with shared `.olean` inodes). `zama_core/upstream.py` (`check_standalone_lean`) and `race/llmprove.py` / `race/fastblast.py` resolve `LEAN_PATH` once and invoke `lean -j 1 -M 4500` directly.
- **Memory ceiling:** `3072 MB` caused a false `lean::memory_exception` on valid 3.5 GB `L-lib-11448`; default raised to `4500 MB` (`ZAMA_LEAN_MEM_MB` / `LLM_LEAN_MEM_MB`).
- **GitHub REST vs GraphQL `search`:** REST `GET /repos/.../pulls?state=open&per_page=100` has a 5,000 req/h quota, whereas GraphQL `search(...)` caps at 30 req/min and bursts cause false rival hits. Use a 5 s REST open-PR cache (`race/llmprove.py`, `race/fastblast.py`).
- **PR creation cap:** GitHub enforces ~80 writes/min and ~500 PRs/h per account (`403 secondary rate limit`). Serialize `pulls` creation (`0.8 s` lock), refresh expired `401` tokens automatically, and enter a 60 s cooldown on `"secondary rate"` (`race/fastpr.py`).

## Sizing workers

- On shared containers, size workers to the cgroup (`cpu.max`, `memory.max`), not to `nproc` or `free`. On a 6.8-CPU pod, 10 Lean workers throttled every period and timed out 26 checks per hour; fewer workers shipped more.

## Race tactics (measured 2026-12-03, full day in `docs/SHIPPING_2026-12-03.md`)

- **First PR merges, so drop on any rival PR.** In L-lib the merged PR was the first PR in 354 of 357 units, leased or not; the lease adds points, not merges. Of 698 PRs we sent after a rival's, 12 merged. Check for a rival PR at start, while working and right before the pull, and drop the unit on any hit, however recent.
- **Race from the public feed, not the board.** Board, `/desk/row`, `/desk/step` and `next` show a unit about 150 s after posting; the public feed lists it 35-55 s after posting, and `/desk/next?gap=N` then leases it with the statement in the answer.
- **Desk limits are per IP.** Every machine and daemon behind one public IP shares `address_per_minute` and `leases_per_address` (64 live leases). Lease only what a machine can actually check; dead leases block new ones.
- **Lease only what you can check.** Heavy L-meta proofs routed to a 16 GB machine died on RAM and check-time caps and none became a leased PR. Send each unit to a machine whose Lean memory fits it, or do not lease it.
- **Copy rival proof shapes, not rival proofs.** A generic lemma plus a small per-unit certificate (`twonot`, `miskill`) and proofs split into many small lemmas beat monolithic `decide` proofs on both size and kernel memory.
- **Coverage beats hardware.** An idle second machine meant missing templates, not missing CPU: measure time from a new template to a working generator.
- **Sleep between waves.** `race/autostealth.py` drops to 0% CPU and API once the batch is exhausted and `race/predict_next.py` watches four signals (new core lemmas, staged desk units, stalled twins, parameter frontiers) to wake before the next wave opens.

## Heavy 14.4k campaign (measured 2026-12-04)

- **Net scoreboard:** `0` new PRs submitted, `0` new points scored. Infrastructure gains landed and verified: fail-closed `ship-proof --remote-lean`, isolated `<tempdir>/zama_oleans_<hash>` overlay cache, `--heavy` radar isolation (`waves_heavy.{txt,json}`), sound exact CNF in `solvers/optimal6/vendor/opt6sat.py`, `solvers/rectcov/` (`30.68 s` Air-verified fixture), and `cadical 3.1.0` + `kissat 4.0.4` deployed on Air M5.
- **Falsified / exhausted 14.4k fronts (do NOT re-run witness searches):**
  - **`optimal6` (44 open rows, `592,477` pts):** `0` SAT, `29` proved UNSAT by exact CNF, `15` timed out at `420 s`. True frontier sits 1 depth/NOT looser (e.g. `L-meta-135923` requires depth 5, not 4; 6 frontier proofs Air-verified at `~2.3 s` each).
  - **`small_inc` (6 rows):** All 6 false as stated (`5x5` tables have exact min `11` vs `<= 10`, Air-verified; Petersen has exact monotone min `20` vs `<= 18`, Air-verified in `80.36 s`; Fano `L-meta-1970` inconsistent; `L-meta-18894` closed).
  - **`Rectangles` (`PG(2,4)`, `AG(2,5)`, `PG(2,5)`):** Complete maximal-biclique pools (`25,236` / `360,905` / `1,565,748`), exhaustive 2-for-1..5-for-4 local search, NuMVC, SA, HiGHS, and two `kissat` encodings all stayed at merged UBs (`16` / `18` / `21`) while targets ask `<= 14`/`13`, `<= 15`, `<= 19`/`17`.
  - **`L-gct-236..239` & `L-gct-179`/`229`:** `236..239` yielded 0 witnesses across 21.4M trinomial pairs (max double-root multiplicity `12`) and 3.6M order->=4 pairwise sums; sibling `L-gct-234` merged at `474,893 B`, leaving negative proofs likely over the `512 KiB` cap. For `179`/`229`, exact analytic Jacobians + full-rank Hessians stalled at spurious `grad ~ 1e-15` basins even on feasible `dim-1` controls.
  - **`air_sat` (`59560`, `20239`, `20213`, `9753`, `25655`, `clb-209`):** `59560` withdrawn by strategy; `20239`, `20213`, `clb-209` taken (`held_now=True`); `25655` shared-rect optimum is `17` (Air-verified `9.30 s`) vs `<= 15`; `9753` row star is `27` (Fano girth 6 blocks pair sharing) vs `<= 26`; `clb-209` reached Hamming `1` at `K=17` and timed out `4x 900 s` in `cadical`/`kissat`.
  - **`speedrun` (`109271`, `25655`, `18683`, `18820`, `42696`):** `fast_synth` / `fast_synth2` hit `H = 1` in `< 1.1 s` and stalled across up to `176.94M` evals (`90.55 s` per run) without reaching `H = 0`; LNS-SAT proved `Th_2(4)` cannot drop `7 -> 6` gates inside `Th_2(16)`; `42696` CNF timed out at `177 s`.
  - **`air_pcx` (`L-pcx-133/151/181/189`):** Blocked when Claude hit its 5h rate limit (`selsym` / `selres2` on `PHP(4,3)` did not close `K=33` after `1,041.1 s`, `0` PRs).
- **Viable heavy pivot (if resumed):** Abandon `<= K` witness sweeps on unclosed rows; attack open lower-bound / refutation counterparts (`L-meta-10008` `> 17` on `PG(2,5)`, `L-meta-109270`, `L-meta-42691` wave, `L-clb-150` wave) via counting/moment bounds or compact UNSAT certificates (`< 512 KiB`), and treat `L-gct-179`/`229`/`219` strictly with exact finite-field / Groebner algebra.


## 2026-12-05 shipping review (pequalnp-auto pipeline, commits 817b154..cb5cf75)
- **Late PRs were our own send queue, not dedup or sight.** 12-03: 1082 of 1942 L-lib PRs landed after a rival PR, losing by a median of 24 s, while `fastpr` (3 REST writes per PR behind one lock, 80 writes/min) took a median of 48 s. Fix: one `git fast-import` + one `git push` per burst (20 branches in 4.9 s), one REST write per PR, pulls every 0.8 s.
- **Final open-PR check right before POST pulls.** The old gate ran before a queue of up to 90 s (23 of our 198 open PRs were dups). Now the 100 newest open PRs are read (<= 2 s old) before every send; if GitHub does not answer, nothing is sent.
- **Rival PR that fails Lean (OWNER rule).** Send over it only if every open rival PR fails Lean and none is merged. Hard units: rival file <= 1000 lines; others: <= 200 lines.
- **Desk starvation = landers.** Merges fell from 200-550/h to 0-216/h after 12-04 04h local; 12,322 open PRs sit on 11,343 units, so `offerable_now=0`.
- **∀ L-lib units:** codex (`codex exec`) solved 5 of 7 in round 1 (median 45 s, rival min 178 s); Lean-verified live first PR on L-lib-24584. DeepSeek via `opencode run` copied files (invalid bench); `claude -p` profiles failed login. Lean `-M 4500` fails with `import Mathlib`; use 6000.
