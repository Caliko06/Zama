# Zama Overnight Architecture & K>=14 Frontier Handoff (for Claude / Any Agent)

Updated: 2026-12-02 22:30 CST | Repo: `https://github.com/Caliko06/Zama`

## 1. Live Autonomous Overnight Stack (Zero-AI, 24/7 Shipping Parity)

Zama runs unattended under macOS `launchd` (`~/Library/LaunchAgents/local.zama-ship.plist`, `caffeinate -is`, P-cores `nice 0`, auto-restart on crash):

- **Mini (`local`, 10 cores, 16 GB):**
  - `watch` supervisor keeping `race`, `autoprobe`, and `triage` alive + Lean RSS/time guard (`8 GB` / `300s`).
  - `race`: `--workers 6 --lean-slots 1 --submit-slots 4 --submit`, `ZAMA_SLOTS=~/pnp-slots/s3..s6`.
  - Fleet weight `ZAMA_FLEET=local:1,angel1@100.123.252.86:3` puts ~75% of solver generation on the Mac Air so Mini stays cool (`load < 8/10cpu`).
- **Mac Air (`angel1@100.123.252.86`, 10 cores, 16 GB, `~/.ssh/id_air`):**
  - **Solver offload:** `fleet.py:run_remote_solver()` uses base64-encoded single-line SSH mux (zero `zsh` quoting bugs; solver timeouts return `SolveResult(ok=False)`, never false `100:COOL`).
  - **5 remote Lean check + PR submit lanes:** `ZAMA_AIR_SLOTS=~/pnp-cal2,~/pnp-cal3,~/pnp-cal4,~/pnp-cal5,~/pnp-cal6` via `fleet.py:RemoteSubmitBridge` (each clone auto-syncs `upstream/main` every 10 min and runs `tools/pnp.sh check + submit` on Air's own CPU/RAM using `~/.local/bin/gh` and `~/.elan/bin`).
  - **Total concurrency:** 6 solver workers (Mini+Air) + **9 check/submit lanes** (1 Mini Lean + 5 Air Lean in parallel).
- **17 registered solvers** (1:1 with Shipping `families.py`):
  `andcount`, `cover6`, `foud6`, `hull`, `inc7`, `notcover6`, `onenot8`, `onerow`, `onerowl`, `oneside`, `sixl`, `sixrow`, `sixub`, `t2b`, `twolit`, `value6`, `value7` — priority-ordered (`10..85`) with fair multi-family round-robin so slow families never starve fast ones.

## 2. Backlog HARD Gatekeeping (`ZAMA_STAGE_HOURS`) + Burst Flush (`./zama flush`)

- **How it works:** Set `ZAMA_STAGE_HOURS=2` in `.env` (default `0` = off).
  - Any unit with `level == "hard"` whose `posted_at` is `>= ZAMA_STAGE_HOURS` hours old is **staged silently**: solved -> verified with standalone Lean (`lake env lean`) -> saved to `runs/staged/<solver>/<unit_id>/` (`state = STAGED`, NO desk lease, NO public GitHub PR).
  - Fresh units and non-`hard` units are completely unaffected and submit live PRs immediately as usual.
- **Burst release:**
  ```bash
  cd ~/Zama
  ./zama flush --dry-run                # inspect staged backlog count by solver
  ./zama flush --solver foud6           # burst-submit all staged foud6 PRs across all 9 Mini+Air lanes
  ./zama flush                          # burst-submit all staged units
  ```
  `flush` automatically drops any unit that gained a rival PR while staged (`has_existing_pr`), submits the rest in parallel across all 9 Mini+Air lanes, and updates `ledger.sqlite`.

## 3. Research Frontier for Claude: Cracking `K >= 14` on `foud6_anynot` (`L-meta-125493` & 23h-old HARD Wave)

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

### Plugging the New Engine Into Zama (<5 min)
1. Follow [AGENTS.md](../AGENTS.md): `./zama inspect <uid>` -> `./zama new-solver foud6_k14 --row ...` -> `./zama test-solver foud6_k14`.
2. Give `foud6_k14` `"priority": 80`; Zama will automatically stage all solved `>=2h` HARD units under `runs/staged/foud6_k14/` (zero leaks to rivals!).
3. Once you have 20–50 verified units staged, run `./zama flush --solver foud6_k14` to burst-ship all PRs across all 9 Mini+Air lanes.
