# Field-Tested Best Practices (pequalnp.com + Lean 4 + Overnight Operations)

These practices come directly from shipping hundreds of merged Lean 4 PRs across Mac Mini M4, MacBook Air M5, and multi-node fleets — every single one solved a real bottleneck or prevented wasted hours.

---

## 1. Never Start a New Theorem Family From Scratch (Differential Extraction)
When a new wave drops and rivals open the first 2 PRs:
1. Pull two merged/open PRs from the same author for that wave.
2. Diff them: in practice, **~94% of the file is identical Lean proof machinery** (e.g., 426 declarations / 229 KB byte-identical), and only **~6% (data tables, witness gates, DAG nodes)** changes per unit.
3. Freeze the invariant 94% as a template under `templates/lean/` (or `solvers/<name>/`).
4. Reimplement the computable checker in Python/C++ and **verify your checker accepts the reference PR's data before generating a single new proof**.
5. Only then write the search that emits new certificate data for fresh units.

## 2. Generate Before Leasing (Solve-Ahead)
- Never lease a unit before you have a locally generated proof ready. Leasing first causes massive release churn (e.g., 1,572/1,668 wasted leases on hard waves) and burns board cooldowns.
- Generate first -> run 0.1 ms `prelint_lean` -> verify locally with Lean 4 -> lease/submit with `tools/pnp.sh submit --unleased` (or `next --proof-of`).

## 3. macOS Performance Gotcha: Never Launch Lean From an Agent/Background QoS Shell
- On Apple Silicon (macOS), processes spawned from background/agent shells can inherit `nice 5` / Background QoS and get pinned to E-cores, making Lean 4 kernel checks run **5× slower**.
- Always run production `zama ship --submit --detach` from a normal interactive terminal or a `launchd` LaunchAgent (`templates/overnight/install-launchd.sh`).

## 4. `prelint_lean` Comment Gotcha
- `pequalnp`'s linter scans the entire file — **including comments** — for forbidden tokens (`sorry`, `native_decide`, misplaced `import`). Never mention those literal keywords even inside Lean `--` comments in your templates.

## 5. Second-Pass Escalation When a Wave Runs Dry
- Fast pass: short C/C++ search budget (`6–25 s`) clears 80% of easy/medium units in seconds.
- Second pass (`again=True` / higher `V6_LOWU_MS`, `FOUD6_BUDGET`, `v6front` `k=12..14`): once easy units are gone, re-run the remaining hard units with deeper budgets and cascade engines (`foud6nb`, `foud6split`, `v6front`) instead of idling.

## 6. Never `pkill` a `launchd` Watchdog Wrapper
- Under macOS `launchd`, killing the parent watchdog script causes `launchd` to SIGTERM the **entire process group**, abruptly killing every Lean verification in flight and leaving stale `.git/index.lock` files.
- Always stop cleanly with `./zama stop` or pause safely with `./zama stealth on`.

## 7. Concurrency & Memory Math on 16 GB Machines
- 12 parallel solve workers on 16 GB RAM -> load average 26 -> **0 proofs in 73 minutes** (every worker misses its deadline).
- Sweet spot on 16 GB Apple Silicon: `--workers 4 --lean-slots 2 --submit-slots 1` (or `--workers 6 --lean-slots 1` for heavy `v6front`/`foud6` waves).

## 8. Measure Timeouts From Production Telemetry
- From 537 verified PRs: Lean check `p50 = 28 s`, `p97 = 194 s`, only 6 exceeded `300 s`.
- A `90 s` cap kills valid `k=12..13` proofs; no cap lets a single hung check deadlock a slot for 15+ minutes. Use `240 s` for Lean, `420 s` for `tools/pnp.sh`, and `240 s` for native solvers.

## 9. Two-Gate Zero-Duplicate PR Discipline
- Check live GitHub (`OPEN`/`MERGED` PRs) + `/desk/row` **before** starting Lean verification AND **immediately before** `tools/pnp.sh submit`. Never skip the second gate — rivals frequently submit while your Lean kernel is running.

## 10. Mechanical Self-Healing > Agent Babysitting
- Keep an AI agent off the hot path. Let `Supervisor` (`flock` + backoff), `recover_stuck_state()` (stale `.git/index.lock` + hung `pnp.sh` + runaway solvers), `caffeinate -is`, and `autoprobe` run 24/7 at **0 tokens**.
- Wake an LLM only when `runs/zeroday_queue.jsonl` records a genuinely uncovered theorem family.
