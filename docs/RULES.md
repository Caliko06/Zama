# Persistent Engineering & Operational Rules

Every rule below was extracted from a real production failure, bottleneck, or wasted-compute incident and converted into a permanent mechanical invariant in Zama.

---

## 1. Concurrency & Memory Discipline
- **Failure observed**: Running 12 parallel solve workers on a 16 GB machine pushed load average to 26 and caused every solve to miss its wall-clock deadline (`0` proofs produced over 73 minutes).
- **Rule**: Keep solve workers bounded (`4–6` on 16 GB machines) and Lean verify slots at `1–2` (`--workers 4 --lean-slots 2 --submit-slots 1`). Never starve CPU/RAM with oversubscribed concurrency.

## 2. Calibrated Timeouts (Measure, Never Guess)
- **Failure observed**: A 90 s Lean check cap killed valid `v6front` `k=12..13` proofs before kernel verification completed (537-PR telemetry: p50=28 s, p97=194 s).
- **Rule**: Default Lean guard timeout is `240 s` (and `420 s` for hung `tools/pnp.sh`, `240 s` for runaway native solvers). Always scope process guards strictly to Zama's own `runs_dir` / `pnp_repo` / `solvers/` paths.

## 3. LB-First Representation Over Brute-Force Search
- **Failure observed**: SAT-based upper-bound descent (`kissat` + unpatched `gen10`) took 501 s across 10 `value6` units with `0/10` passing; blind `vmax` descent wasted compute on impossible sizes.
- **Rule**: Compute the fast lower bound first (`lowu_gen` in 0.01–0.08 s), then search directly at `k = k_lb` with multi-threaded native C/C++ (`cgp6_fast`). Skip `k` values already attempted by earlier cascade stages (`v6front` skips `k_lb` already missed by `lowu_gen`, capped at 600 states).

## 4. Cascade Engines Inside One Plugin
- **Failure observed**: A single search strategy (`foud6` alone or `lowu_gen` alone) hits a structural wall on hard instances that a complementary certifier (`foud6nb`, `foud6split`, `v6front`) solves in seconds.
- **Rule**: Chain fast-to-deep deterministic engines inside the same solver plugin (`lowu_gen` -> `v6front` -> `gen10_dev`; `foud6` -> `foud6nb` -> `foud6split`) and enforce the `< 524,288` byte limit before returning `OK`.

## 5. Mechanical Self-Healing Over Manual/Agent Babysitting
- **Failure observed**: Overnight runs stalled silently on stale `.git/index.lock` files left by killed git processes, frozen slots, or duplicate watchdogs spawned after hot-reloads.
- **Rule**:
  - Single-instance `flock` on every supervisor (`runs/.supervisor.lock`).
  - Automatic `recover_stuck_state()` in `Supervisor.tick()` clears stale `.git/index.lock` (>60 s when no live `git` process exists) and terminates hung `tools/pnp.sh` / solver subprocesses.
  - Wrap detached macOS runs with `caffeinate -is` automatically so sleep never kills overnight runs.

## 6. Two-Gate Zero-Duplicate PR Guard
- **Failure observed**: Checking only `/desk/board` missed open GitHub PRs; checking only before solving missed rivals who submitted while Lean was verifying.
- **Rule**: Check both live GitHub (`OPEN`/`MERGED`) and `/desk/row` before work AND immediately before `tools/pnp.sh submit`. Never bypass duplicate guards.

## 7. Template-First Solver Creation & Solver-Mtime Auto-Retry
- **Failure observed**: Writing Lean boilerplate from scratch introduced subtle `set_option` / import-order / arity mismatches, and fixed solvers did not automatically re-attempt previously failed units.
- **Rule**: Build every new solver from `templates/solver_skeleton/` + an existing verified Lean engine template, verify with `prelint_lean` + `check_statement_match` + `./zama verify --standalone`, and rely on solver-mtime tracking so updated solvers automatically retry prior failures.

## 8. Exact `tools/pnp.sh` Submit Contract & Repo Guard
- **Failure observed**: Passing `<lean_file>` to `pnp.sh submit` or putting `--unleased` before `<unit_id>` caused 100% `submit_fail`; running `git checkout -f main` without checking for `lean/PEqualNP` reverted uncommitted edits in `~/Zama` during unit tests.
- **Rule**: Always stage into `gap.file` from `.pnp/<unit_id>.json`, run `tools/pnp.sh check <unit_id>`, then `tools/pnp.sh submit <unit_id> [--unleased]`, and reset to `main` ONLY inside a verified `pequalnp-proofs` checkout (`(pnp_repo / "lean" / "PEqualNP").is_dir()`).

## 9. Single-Fetcher Board Cache (Zero HTTP 429)
- **Failure observed**: Independent polling from `race`, `autoprobe`, and `burst_claim` burned `pequalnp.com`'s per-minute IP quota (`429 address_per_minute`), blocking `pnp.sh next` from leasing verified proofs.
- **Rule**: Only `race.py` polls `/desk/board` (every 12 s) and atomically writes `runs/board_cache.json`. `autoprobe` and `triage` read `board_cache.json` (TTL 45–60 s) with zero extra desk HTTP calls, and `_run_desk` honors `retry_after_s` on 429.

## 10. Backpressure & Fresh-First Queue Discipline
- **Failure observed**: Dumping 733 backlog units into `solve_q` starved newly-dropped waves and stranded 59 solved proofs behind slow `foud6` retries.
- **Rule**: Sort candidates `fresh -> offerable -> lowest value_max -> highest points`, cap backlog enqueues at `3 * workers` while taking all fresh units immediately, run `lean_slots=1` on 16 GB hosts, and stop retrying permanent rejections (`REFUSED`, `waits for review`, `already proved`).

## 11. Strict Autoprobe Statement & Kind Gate
- **Failure observed**: `check_statement_match` returned `True` when `statement` was missing, causing `autoprobe` to register `value6` (`V_*.lean`) on `prove` units (`L-meta-96905`, `L-meta-44834`) and creating an infinite `submit_fail` loop.
- **Rule**: Reject empty statements and reject `V_*.lean` proofs on non-`value` units in `autoprobe.py`.

## 12. Clean Shutdown & Explicit Lean Toolchain
- **Failure observed**: `zama stop` left orphan `lean` processes burning CPU; `solvers/value7/w7.py` crashed in 0.1 s with `no default toolchain configured` when `elan` lacked `ELAN_TOOLCHAIN`.
- **Rule**: `stop_supervisor` kills any `lean` process scoped strictly to `cfg.runs_dir`; native solvers invoking `lean` load `ELAN_TOOLCHAIN` from `$PNP_REPO/lean/lean-toolchain`.

## 13. Direct & Remote Lean Verification (Isolated Overlay, Symlink-Safe, Clean Timeout)
- **Failure observed**: `lake env` failed with error 17 on symlinked `.lake/packages`; non-login SSH commands failed with `lean: command not found`; writing helper `.olean`s into `.lake/build` crashed when `.lake/build` was a broken symlink or raced across concurrent processes, and timed-out remote SSH left orphan `lean` processes alive.
- **Rule**: `_resolve_remote_lean_env` (`zama_core/fleet.py`) and `UpstreamBridge._resolve_lean_env` (`zama_core/upstream.py`) prepend `$HOME/.elan/bin:/opt/homebrew/bin`, prioritize `elan which lean`, try `lake env` once, and fall back to resolving `LEAN_PATH` directly. Missing or stale transitive `PEqualNP.*` (non-`Outside`) `.olean` modules are compiled automatically in topological DFS order into an isolated per-workspace temp overlay cache (`<tempdir>/zama_oleans_<hash>` via `tempfile.gettempdir()`) guarded by `fcntl.flock`, mtime freshness checks, and atomic replace without touching shared `.lake/build`. Remote checks run inside dedicated process groups with `os.killpg` cleanup on timeout (`./zama verify --standalone --remote`, `./zama ship-proof --remote-lean`).

## 14. Fail-Closed Per-Unit Dedup & Complete Lint Coverage
- **Failure observed**: GitHub GraphQL queries (`gh pr list --limit 400`) and bounded REST `/pulls` pages (`max_pages` * 100) only cover a recent slice when thousands of open PRs exist (`>14,000`), and failing-open on `/desk/row` or `gh` errors risked duplicate PRs; `prelint_lean` only caught `axiom` at line starts.
- **Rule**: `fetch_open_pr_units_rest` (`zama_core/upstream.py`) is strictly a bounded recent-PR pre-filter for board scans (`race.py`). Per-unit shipping (`ship-proof`) uses fail-closed Gate 1 (`/desk/row`) + Gate 2 (`check_open_pr_for_unit_github` via `search/issues`) both before and after Lean verification, returning exit code `2` + JSON `SKIPPED` when claimed and `1` on API failure. `prelint_lean` checks `\bsorry\b`, `\bnative_decide\b`, and `\baxiom\b` on every line.

## 15. Honest Solver Budgets & Read-Prior-Art-Before-Coding Gate
- **Failure observed**: Wrapping 35–340s solvers (`foud6`, `t2b`, `onenot8`) in a 25s cutoff wasted sweeps; re-encoding SAT problems (`opt6_sat.py`) or `grep -rn` across `Outside/` without checking Lean kernel definitions or already-merged `Outside/` proofs caused silent encoder mismatches and context blowups.
- **Rule**: Before writing a new solver or SAT encoder, read the exact Lean definitions in `PEqualNP/Defs/` + `Library/` and 1–2 recent merged proofs in the same family; never run unbounded `grep -rn` across `Outside/`; always run slow solvers at >= their declared `timeout_s` or prove why a structural change is needed.

## 16. Heavy Milestone Mode (Eliminate PR-Count Speed Bias)
- **Failure observed**: Default fresh-first / priority sorting starved >=10,000-pt open/hard backlog milestones behind small warmup units, and heavy triage clobbered the balanced `runs/waves.{txt,json}` radar.
- **Rule**: Use `ZAMA_MODE=heavy` / `ZAMA_MIN_POINTS=10000` (or `--heavy` / `--balanced` / `--min-points` on `race` and `triage`) to filter out low-point speed waves and rank targets strictly by `points DESC` / `max_points DESC`; filtered triage writes isolated `runs/waves_heavy.{txt,json}` without overwriting balanced radar files. Ship single breakthrough proofs cleanly via `./zama ship-proof <unit_id> <lean_file> --remote-lean`.

## 17. Feasibility-First & Calibration Gate for `pr_open == 0` Heavy Rows
- **Failure observed**: Hours of search compute were spent hunting `<= K` witnesses on 14,400-pt `pr_open == 0` units whose stated bounds sit 1–5 gates below the true minimum (`optimal6`, `small_inc`, `rectcov`, `L-meta-25655`, `L-meta-109271`) or whose desk state changed to `withdrawn`/`held_now=true` (`L-meta-59560`, `20239`, `20213`, `clb-209`).
- **Rule**: Before building any search engine on a `pr_open == 0` heavy row:
  1. Hydrate live `/desk/row?gap=<id>` (`d["gaps"][0]` — verify `offerable_now`, not `withdrawn`/`checked`, not `held_now`) and compare merged sibling bounds.
  2. Require a mandatory **known-feasible calibration test** (`K+1`, `dim-1`, or a merged sibling table) before trusting negative outcomes or tuning search parameters; if an optimizer stalls on known-feasible controls, abandon that optimizer immediately.
  3. Stop local witness search once Hamming error hits `H = 1` fast and plateaus across 10M+ evaluations without hitting `H = 0`; pivot to open `refute` / lower-bound twins instead.

## 18. Banned Dead-End Representations
- **Failure observed**:
  - Naive one-hot operand-selector CNFs (`hc_31.cnf`, `m25655`, `m42696`, `m18683`, `clb-209`) hung for 177–900 s in both `cadical` and `kissat` (0 SAT, 0 UNSAT), even on known-SAT `K=9` `5x5` tables.
  - Nonconvex quartic gradient descent on `SO(M, C)` for `L-gct-179`/`229` stalled at spurious `grad ~ 1e-15` stationary basins (`ver400 = 5.94e-2` at feasible `dim=4`).
- **Rule**: Do not deploy naive one-hot operand-selector CNFs on `K >= 9` circuits or random-start gradient descent on polynomial varieties. Exact `K >= 9` circuit synthesis/refutation requires Lean-semantics-sound normal forms and symmetry breaking (`solvers/optimal6/vendor/opt6sat.py`); algebraic varieties require exact symbolic, finite-field, or Groebner methods.

## 19. Exact Lean Kernel Semantics & Proof Idioms Gate
- **Failure observed**: Off-spec encodings and invalid proof tactics wasted runs because Lean's exact semantics differed from informal expectations (`Circuit.depth` maximizing `.not`'s dummy second operand, `.output` wire index being unconstrained, `GateOp` lacking `DecidableEq` causing `<;> decide` failures).
- **Rule**: Read `PEqualNP/Defs/` verbatim before encoding any constraint or proof emitter:
  - `Circuit.depth` maximizes over ALL listed inputs on `.not`; `FanInTwo` permits 0-, 1-, and 2-operand gates; `C.output` is an unconstrained `Nat`.
  - `PEqualNP.MetaComplexity.tableIndex` is LSB-first.
  - `GateOp` has no `DecidableEq`: `RepSizeAtMost` gate-set checks must close with `rcases hg with rfl | ... <;> simp`, not `<;> decide`.

## 20. Air M5 Compute Hygiene & Anti-Overlap Discipline
- **Failure observed**: Overlapping assignments burned tokens on the same targets (`25655`), background SSH commands without stdin redirection hung (`rc=124`), unmaintained rate-limited sessions risked stranding unsaved scratch logs (`heavy-air-pcx-1`), and running Lean locally failed when local `~/pnp/lean` lacked Mathlib `.olean`s.
- **Rule**:
  - Assign strictly disjoint unit IDs per worker/delegate.
  - Whenever local `~/pnp/lean` lacks Mathlib `.olean`s, route Lean verification straight to Air M5 (`./zama verify ... --standalone --remote` and `./zama ship-proof ... --remote-lean`).
  - Detach remote Air SSH jobs with `</dev/null >file.log 2>&1 &`, keep Python scripts executed on Air compatible with Python `3.9.6`, and write findings incrementally to committed workstream docs so rate limits never strand discoveries.

