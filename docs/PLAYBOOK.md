# Zama Playbook: From Zero to Merged PRs (Mechanical-First, Overnight)

This playbook documents the exact workflow that produced hundreds of merged PRs on [pequalnp.com](https://pequalnp.com) with minimal LLM token spend, deterministic C/C++20 engines, reusable Lean 4 templates, and unattended overnight operation.

---

## 1. Create From Templates, Never From Scratch

Writing a Lean 4 proof file from zero for every new wave is slow and brittle. Every high-throughput solver in Zama separates **two layers**:

1. **A reusable Lean 4 proof-engine template** (verified once, parameterized by `@@MOD@@`, `@@TAB@@`, or `__UID__` / `__T__`):
   - `solvers/value6/ref/lowu_engine.lean` — LowU + Markov-1/2 certificate kernel
   - `solvers/value6/ref/v6front_head.lean` — ExactFront chunked-BFS certifier (`k=12..14`)
   - `solvers/foud6/foud6_head.lean`, `foud6nb_head.lean`, `foud6split_head.lean` — 6×6 bitLane DAG, `noptNB`, and `rootFree_split` engines
   - `solvers/onerowl/one_livel.lean`, `solvers/sixl/six_livel.lean`, `solvers/onerow/onerow_live.lean`, `solvers/oneside/oneside_p4.lean`, `solvers/andcount/andcount.lean`
2. **A fast native C/C++20 search binary** that searches in milliseconds and emits only the compact witness + certificate DAG (JSON or Lean data lines) plugged into the template.

### Fast Path to a New Solver Plugin
```bash
cp -r templates/solver_skeleton solvers/<new_family>
```
1. Inspect an uncovered unit from `runs/zeroday_queue.jsonl` (or `./zama vigia --once --json`).
2. Check if an existing Lean engine template already covers the predicate (`HasCircuitSize`, `FanInTwo`, `ReadsBack`, `notCount`, `Monotone2`). First let `./zama autoprobe --once` test every existing solver automatically.
3. If the family is genuinely new, adapt the closest template under `solvers/` instead of writing Lean tactics from scratch.
4. Keep the emitted `.lean` file strictly under `524,288` bytes (`512 KiB`) and verify on one real unit:
   ```bash
   ./zama verify <UNIT_ID> <OUT.lean> --standalone
   ```
5. `race` and `autoprobe` hot-reload `solvers/` automatically and clear prior failures whenever a solver's file mtime changes.

---

## 2. The Exact Path to Merged PRs

Every unit moves through a strict deterministic pipeline designed to minimize wasted compute and eliminate duplicate or rejected PRs:

1. **Board scan & priority (`race.py`)**:
   - Prioritize fresh 0-PR waves and high-value units.
   - Filter out units already claimed or with an `OPEN`/`MERGED` PR on GitHub.
2. **LB-first deterministic cascade (`solvers/`)**:
   - **Example (`value6`)**: Instead of burning 20–85s in SAT or descending blindly from `vmax`, `value6` computes the exact provable lower bound first (`lowu_gen` in 0.01–0.08s), searches directly at `k = k_lb` with multi-threaded `cgp6_fast`, falls back to `v6front` chunked-BFS for `k=12..14` (capped at 600 states, skipping `k` already missed by `lowu`), and only uses `cgp6 + gen10_dev` for monotone (`markov=0`) edge cases.
   - **Example (`foud6`)**: Cascades `foud6` (fast bitLane DAG) -> `foud6nb` (`noptNB` + root-splitting for `<=1 NOT`) -> `foud6split` (`rootFree_split` for `<=1`, `<=2`, or unrestricted NOT).
3. **0.1ms Local Pre-Lint (`upstream.py`)**:
   - Rejects `sorry`, `native_decide`, >512 KiB files, misplaced imports, and disallowed `set_option` *before* spawning Lean.
   - Verifies exact statement arity & predicates (`HasCircuitSize`, `ReadsBack`, `notCount`, `Fin`).
4. **Bounded Lean 4 Kernel Verification**:
   - Cap concurrent Lean checks (`--lean-slots 1..2` on 16 GB RAM) so memory pressure never stalls the machine.
   - Guard Lean processes at `240s` (empirically calibrated from 537 PRs: p50=28s, p97=194s, enough for `v6front` `k=12..13`).
5. **Two-Gate Zero-Duplicate PR Guard + Solve-Ahead Submit**:
   - Re-check live GitHub (`OPEN`/`MERGED`) and `/desk/row` *right before* `tools/pnp.sh submit` so we never race into a duplicate PR if a rival submitted while Lean was checking.
   - Retry once automatically on transient GitHub push/unpack errors.

---

## 3. Depend Less on Agents, More on Mechanics

| Task | Mechanical (0 tokens, deterministic) | AI Agent (optional, on-demand) |
|---|---|---|
| Known families (`value6`, `value7`, `foud6`, `sixl`, ...) | C/C++20 + Lean templates | Never |
| New wave matching an existing solver | `zama autoprobe` (hot-reloads `auto_waves.json`) | Never |
| Deadlocked `.git/index.lock`, hung `pnp.sh`, runaway Lean/solver | `watch.py` (`guard_lean_processes` + `recover_stuck_state`) | Never |
| Process crashes & restarts | `Supervisor` (`flock` + exponential backoff) + `launchd`/`systemd` | Never |
| Genuinely novel zero-day theorem family | Queued in `runs/zeroday_queue.jsonl` | Wake agent once to distill a new C/C++ + Lean template plugin |

**Golden rule**: Never pay an LLM to prove 100 individual theorems when you can spend one session turning the family into a deterministic solver plugin under `solvers/`.

---

## 4. Staying Active All Night Unattended

### Option A: One-command detached mode (macOS & Linux)
```bash
./zama ship --submit --detach
```
- Uses exclusive `flock` (`runs/.supervisor.lock`) so duplicate supervisors can never spawn.
- On macOS, `ensure_supervisor_running()` automatically wraps `zama watch` with `caffeinate -is` so the machine never sleeps mid-run (disable with `ZAMA_NO_CAFFEINATE=1`).
- Every 5s, `Supervisor.tick()` restarts crashed workers with exponential backoff, enforces the scoped Lean RSS/time guard (`240s`), and runs `recover_stuck_state()` (clearing stale `.git/index.lock` >60s, killing hung `tools/pnp.sh` >420s and runaway solvers >240s).
- Monitor anytime without interrupting the run: `./zama ui` (or `./zama ui --snapshot`).
- Pause without killing: `./zama stealth on` / `./zama stealth off`.
- Stop cleanly: `./zama stop`.

### Option B: Persistent OS Service (`launchd` on macOS / `systemd` on Linux)
- **macOS**: `./templates/overnight/install-launchd.sh` (installs `local.zama-ship` with `caffeinate -is` + `KeepAlive` + `ThrottleInterval=60`). Remove with `uninstall-launchd.sh`.
- **Linux**: Install `templates/overnight/zama-ship.service` under `~/.config/systemd/user/`.

### Option C: Zero-Token Overnight Guardian (`night_watch.sh`)
```bash
# Optional: wake an AI CLI ONLY on unrecoverable stalls or zero-day waves (max once per 20 min)
ZAMA_NIGHT_AGENT_CMD='claude -p --model opus --effort medium' ./templates/overnight/night_watch.sh
```
Without `ZAMA_NIGHT_AGENT_CMD`, `night_watch.sh` runs at **0 tokens** as an extra mechanical safety net.
