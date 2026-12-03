# Zama Operations Runbook (Zero-AI)

Human-operable runbook assuming zero AI services. Every workflow below uses standard shell commands, `make`, and `./zama`.

## 1. Fresh Clone to Overnight Production (5 Commands)

```bash
git clone <zama-repo-url> Zama && cd Zama
make init && $EDITOR .env        # set PNP_REPO, PNP_HANDLE (and optional ZAMA_SLOTS / ZAMA_FLEET / ZAMA_AIR_SLOTS)
make build                       # compile all C/C++20 deterministic solvers
make doctor && make test         # verify toolchain, upstream pnp.sh, solvers, and unit tests
make install-overnight           # macOS launchd (`local.zama-ship`); Linux: see templates/overnight/zama-ship.service
```

For an interactive foreground run instead of `launchd`: `./zama ship --submit` (or `make ship` for dry-run without submitting PRs).

## 2. Daily Monitoring & Debugging

| Task | Command |
|---|---|
| One-shot live status (workers, ledger, staged, fleet) | `make status` (or `./zama ui --snapshot`) |
| Interactive curses dashboard | `make ui` (or `./zama ui`) |
| Environment, `pnp.sh`, and solver health check | `make doctor` (or `./zama doctor`) |
| Live `launchd` supervisor log | `tail -f runs/logs/launchd.log` |
| Structured per-unit JSONL event stream | `tail -f runs/events.jsonl` |
| Fleet node probe & weights | `./zama fleet` |
| Ledger totals & recent receipts | `./zama ledger` |
| Sync updated solvers/code to Air node | `make sync-air` (override with `AIR_TARGET=user@host`) |

Check `launchd` process state on macOS:
```bash
launchctl print "gui/$(id -u)/local.zama-ship" | grep -E '^\s*(state|pid|last exit code) ='
```

## 3. Pausing, Stopping & Recovering Stuck States

- **Safe pause (keeps `launchd` alive, stops new work)**: `./zama stealth on` (resume with `./zama stealth off`, check with `./zama stealth status`).
- **Clean stop (kills supervisor + scoped `runs/` Lean procs)**: `./zama stop`.
- **Never `pkill` the `launchd` wrapper**: macOS SIGTERMs the entire process group, killing in-flight Lean checks and leaving `.git/index.lock`. To restart the LaunchAgent cleanly:
  ```bash
  ./zama stop
  launchctl kickstart -k "gui/$(id -u)/local.zama-ship"
  ```
- **Uninstall LaunchAgent**: `./templates/overnight/uninstall-launchd.sh`.
- **Stale `.git/index.lock` or hung `pnp.sh`**: `Supervisor.tick()` auto-clears `.git/index.lock` older than 60 s when no `git` process is running, and terminates hung `pnp.sh` (>420 s) or solvers (>240 s). If a slot clone is still dirty after a power loss:
  ```bash
  git -C ~/pnp-slots/s1 checkout -f main && git -C ~/pnp-slots/s1 clean -fd
  ```
- **Stuck `QUEUED_SUBMIT` / `SOLVING` units in SQLite**: restarting `race` automatically runs `Ledger.recover_stale_units()` to re-queue pending submits and release stale active units.
- **HTTP 429 rate-limit**: verify only one Zama supervisor is running (`runs/.supervisor.lock` + `ps aux | grep zama`). `race.py` automatically honors `retry_after_s` and serves `autoprobe`/`triage` from `runs/board_cache.json`.

## 4. Flushing Staged Backlog (`ZAMA_STAGE_HOURS > 0`)

When `ZAMA_STAGE_HOURS` is enabled, locally Lean-verified proofs for older HARD units accumulate in `runs/staged/<solver>/<unit_id>/` instead of blocking fresh waves.

```bash
make flush-dry                          # preview staged count, solver breakdown, and first 25 units
./zama flush --solver foud6 --limit 10  # selective flush
./zama flush                            # burst-submit all staged units across all Mini + Air lanes
```

`flush` re-checks GitHub for rival PRs before submitting, removes each staged directory once `SUBMITTED` or `PR_EXISTS`, and records receipts in `ledger.sqlite`.

## 5. Known Optional External Wrapper Paths

Two legacy Shipping solver plugins delegate to optional local scripts outside the Zama repo. If those scripts are absent on a fresh machine, the plugins exit non-zero gracefully without affecting any self-contained solver:

- `solvers/onenot8/solve.py` -> `~/pequalnp-auto/pipeline/sol/onegen.py`
- `solvers/t2b/solve.py` -> `~/Sessions/pnp-10x/fam2/t2/gen_t2.py`

All primary solvers (`value6`, `value7`, `foud6`, `onerow`, `onerowl`, `sixl`, `sixrow`, `sixub`, `cover6`, `notcover6`, `andcount`, `hull`, `inc7`, `oneside`, `twolit`) are self-contained under `solvers/` and built by `make build`.
