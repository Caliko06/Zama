# Zama Architecture

Deterministic Lean 4 proof pipeline for `pequalnp.com` (`open-goat/pequalnp-proofs`). Everything on the hot path is Python 3 stdlib + C/C++ + Lean 4 + upstream `tools/pnp.sh`. No AI service is needed to build, run, debug or extend it. Day-to-day commands live in `docs/OPERATIONS.md`; the "why" behind each invariant lives in `docs/RULES.md`.

## 0. Build, toolchains, verification

| Piece | Pinned by | Checked by |
|---|---|---|
| Python >= 3.10, stdlib only (tested 3.15.2) | `pyproject.toml` `requires-python` | `make doctor` |
| `cc`, `c++`, `clang++` (tested Apple clang 17) | each `solvers/*/solver.json` `"build"` | `make doctor`, `make build` (fails if a `-o` output is missing) |
| Lean for the `inc7` native oracle | `solvers/inc7/kool/lean-toolchain` (`v4.36.0`, `KO.c` is Lean-generated C, needs matching `leanc`) | `make doctor` (`lean inc7`, `leanc`) |
| Lean + Mathlib for proof checks | upstream `$PNP_REPO/lean/lean-toolchain` (owned by pequalnp) | `make doctor` (`lean upstrm`) |
| `rustc` (optional TUI, single std-only file, tested 1.100) | none; any stable works | `make doctor` WARN; `./zama ui` falls back to Python |

```bash
make init && $EDITOR .env      # PNP_REPO, PNP_HANDLE
make build                     # TUI + every native solver
make doctor                    # FAIL = something build/verify needs is missing
make verify                    # CI-equivalent: clean clone of HEAD -> init, build, doctor, tests, test-solver, full Lean if PNP_REPO set
```

`make verify` tests the committed tree, not uncommitted edits. It needs no network except what Lean/`lake` already cached in `$PNP_REPO`.

### External deps (not vendored)

| Dep | Used by | Config | If missing |
|---|---|---|---|
| upstream clone with `tools/pnp.sh` | Lean checks, lease, submit | `PNP_REPO` | doctor FAIL; nothing verifies |
| `gh` (authenticated) | rival-PR gate, submit | `gh auth login` | doctor FAIL; `--submit` impossible |
| `onegen.py` (+ its `on8s/` tree) | `solvers/onenot8` | `ZAMA_ONEGEN` | solver exits 1 (`solver_fail`), doctor WARN |
| `gen_t2.py` (+ `~/pequalnp-auto/gen_dir3.py`, `sa6_dec`) | `solvers/t2b` | `ZAMA_T2GEN` | same |
| claimed-units file | Python TUI rival map | `ZAMA_CLAIMED_FILE` | TUI shows no rival timestamps |
| Mac Air fleet (`~/Zama` + clones on the remote) | remote solve/submit lanes | `ZAMA_FLEET`, `ZAMA_AIR_SLOTS`, `ZAMA_SSH_KEY` | local-only operation |

Solver tuning knobs (`FOUD6_BUDGET`, `V6_LOWU_MS`, `UB_T`, ...) are plain env vars with in-code defaults: `grep -n os.environ solvers/<name>/*.py`.

## 1. Data flow: board -> solver -> lint -> Lean -> submit -> ledger (`zama_core/race.py`)

```
/desk/board (12 s poll, only race.py fetches; others read runs/board_cache.json)
   |  fresh -> offerable -> lowest value_max -> highest points
   v
[ solve_q ]  N solve workers (local or hashed FleetNode)
   |  SolverRegistry.match(row) -> solvers/<name>/solve.py <row.json> <out_dir> -> "OK <path> [k=N]"
   |  prelint_lean (<1 ms): forbidden tokens, imports, size < 524,288 B; statement match
   v
[ lean_q ]   lean_slots workers, smallest file first; `lake env lean` in $PNP_REPO/lean (240 s)
   |  gate 1: live GitHub + /desk/row rival check
   +---> HARD unit older than ZAMA_STAGE_HOURS (>0): runs/staged/<solver>/<unit_id>/ (STAGED, flushed by `./zama flush`)
   v
[ submit_q ] round-robin over local ZAMA_SLOTS + remote ZAMA_AIR_SLOTS lanes
   |  gate 2: rival check again -> tools/pnp.sh check <uid> -> tools/pnp.sh submit <uid> [--unleased]
   v
GitHub PR + ledger.sqlite (receipts append-only; units state machine)
```

Every step writes a structured event to `runs/events.jsonl` and a receipt to `ledger.sqlite`. Crash recovery: on start, `Ledger.recover_stale_units()` re-queues `QUEUED_SUBMIT` and releases stale `SOLVING`. Failed `(unit, solver)` pairs are skipped until that solver's source digest changes, so editing a solver retries its failures automatically.

## 2. Solver plugin contract (`zama_core/registry.py`)

`solvers/<name>/solver.json`, auto-discovered and sorted by `(priority, name)`:

```json
{
  "name": "value7",
  "family": "L-meta-value7",
  "match_regex": "The 7-input function with table \\d+ has an AND/OR/NOT circuit",
  "command": ["python3", "solve.py", "{row}", "{out_dir}"],
  "build": ["cc", "-O3", "ub7/cgp7.c", "-o", "ub7/cgp7"],
  "timeout_s": 75,
  "priority": 70
}
```

- `{row}` and `{out_dir}` are the only placeholders. `build` runs with the solver dir as cwd; every `-o <path>` is a required output (`make build` and doctor fail if it is missing).
- Exit 0 and print `OK <abs .lean path>` (`k=<val>` for `kind == "value"`); anything else is `solver_fail`. Never emit a proof the solver did not compute.
- `runs/auto_waves.json` (written by `autoprobe`) adds regex -> existing-solver routes without a restart.

## 3. State

| Where | What |
|---|---|
| `ledger.sqlite` (WAL) | `receipts` (append-only, dedup, `./zama export` -> JSONL), `units` state machine, `waves`, `nodes` (fleet health) |
| `runs/board_cache.json` | last board, single writer |
| `runs/events.jsonl`, `runs/logs/` | per-unit events, supervisor logs |
| `runs/staged/` | locally Lean-verified proofs awaiting `./zama flush` |
| `runs/.supervisor.lock` | `flock` single-instance guard |

## 4. Decisions (and why)

1. **launchd on macOS, not a background shell.** Background/agent shells inherit Background QoS and land on E-cores: Lean checks run ~5x slower. `templates/overnight/local.zama-ship.plist` + `caffeinate -is` keeps P-cores and no sleep. Never `pkill` the wrapper (launchd SIGTERMs the whole group).
2. **Single board fetcher.** Independent pollers tripped HTTP 429 (`address_per_minute`) and blocked `pnp.sh next`. Only `race.py` polls; others read the cache.
3. **Base64 payloads over muxed SSH (`zama_core/fleet.py`).** No shell quoting, no `scp`, one persistent `ControlMaster` per node.
4. **Staging old HARD units.** Backlog must not occupy lanes needed by fresh waves; it is verified locally and burst-flushed later.
5. **Solve before lease.** Leasing first wasted >90 % of leases on hard waves; Zama only leases/submits a proof that already passed local Lean.
6. **Plugins are self-contained dirs.** A human can add, test and delete a family without touching `zama_core` (`./zama new-solver`, `./zama test-solver`).

## 5. Failure modes and how to debug each

| Symptom | First command | Usual cause / fix |
|---|---|---|
| `make build` FAIL for a solver | `cd solvers/<name> && <its build command>` | missing compiler, or Lean toolchain mismatch for `inc7` (`elan toolchain install $(cat solvers/inc7/kool/lean-toolchain)`) |
| `solver_fail` on every unit of a family | `./zama test-solver <name> --row runs/work/<id>/row.json --no-lean` | solver bug, timeout (`timeout_s`), or external generator missing (`make doctor` WARN lines) |
| `lint_fail` | `./zama verify <uid> <file.lean> --row <row.json>` | forbidden token (also inside comments), disallowed import, file >= 512 KiB, statement mismatch |
| `lean_fail` | `cd $PNP_REPO/lean && lake env lean <file.lean>` | real proof error, or `$PNP_REPO` out of date with upstream (`git -C $PNP_REPO pull`) |
| Lean timeouts / everything slow | `ps -o pid,nice,command -p $(pgrep -f 'lean ')` | Background QoS (decision 1) or oversubscription (`RULES.md` §1) |
| HTTP 429 from desk | `ps aux \| grep 'zama'` | more than one supervisor; check `runs/.supervisor.lock` |
| `submit_fail` | `tail -50 runs/events.jsonl` | rival PR (gate 2), dirty slot clone (`git -C <slot> checkout -f main && git -C <slot> clean -fd`), `gh` auth |
| Units stuck `SOLVING` / `QUEUED_SUBMIT` | `./zama ledger` | restart the supervisor; `recover_stale_units()` re-queues them |
| Stale `.git/index.lock` in a slot | `ls -la <slot>/.git/index.lock` | auto-cleared after 60 s with no live git; else remove by hand |
| Remote lane down | `./zama fleet` | SSH key/host (`ZAMA_SSH_KEY`, `ZAMA_FLEET`); node cools down 60 s then retries |
