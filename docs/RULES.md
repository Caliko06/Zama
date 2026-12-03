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
