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
| Worker crashes & restarts (while started) | `Supervisor` (`flock` + exponential backoff) | Never |
| Genuinely novel zero-day theorem family | Queued in `runs/zeroday_queue.jsonl` | Wake agent once to distill a new C/C++ + Lean template plugin |

**Golden rule**: Never pay an LLM to prove 100 individual theorems when you can spend one session turning the family into a deterministic solver plugin under `solvers/`.

---

## 4. Running Overnight

Open `./zama ship --submit` in a normal terminal and press `a`. The supervisor keeps running after you quit the TUI:
- One supervisor per checkout (`flock` on `runs/.supervisor.lock`); `caffeinate -is` on macOS (`ZAMA_NO_CAFFEINATE=1` disables it).
- Every 5 s, `Supervisor.tick()` restarts crashed workers with backoff, enforces the scoped Lean RSS/time guard and clears stale `.git/index.lock` (>60 s) and hung `tools/pnp.sh` (>420 s).
- Watch it: `./zama ui` (or `--snapshot`). Pause: `./zama stealth on|off`. Stop: `./zama stop` or `k`.

Zama has no service, timer or watchdog that starts it. `zama watch` exits with code 3 unless the TUI launched it.
