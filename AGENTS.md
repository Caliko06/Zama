# Zama — Agent Guide (New Wave -> Solver -> Live PR in <5 min)

Zama is an autonomous solver and PR-shipping engine for `pequalnp.com` (`open-goat/pequalnp-proofs`).
Every solver is a self-contained plugin under `solvers/<name>/`. Live `zama watch` hot-reloads new/edited solvers, auto-builds missing native binaries, and automatically retries units whose solver digest changed.

## 5-Step Recipe for Any New Wave

1. **Find the top uncovered wave:**
   - Read `runs/waves.txt` or run `./zama triage --waves`.
   - Inspect a wave dossier in `runs/triage/<wave_hash>/DOSSIER.md` (if present), or hydrate any unit/wave directly:
     ```bash
     ./zama inspect <unit_id_or_wave_hash>
     ```
     This fetches `/desk/row?gap=<uid>` (`row.json` with `statement`, `template`, `imports`, `kind`, `value_max`), pulls up to 2 rival PR `.lean` files, and writes `rival_diff.patch` under `runs/work/<id>/`.

2. **Scaffold the solver plugin:**
   ```bash
   ./zama new-solver <name> --row runs/work/<id>/row.json
   ```
   Creates `solvers/<name>/{solver.json, solve.py, template.lean}` and saves the fixture to `tests/fixtures/sample_<name>.json`.

3. **Implement `solvers/<name>/solve.py` (and optional C/C++ engine):**
   - **Contract:** `python3 solve.py <row.json> <out_dir>`
     - Writes ONE complete `.lean` file into `<out_dir>`.
     - Prints `OK <abs_path>` (for `prove`/`refute`) or `OK <abs_path> k=<val>` (for `kind == "value"`).
     - Non-zero exit or no `OK` line = `solver_fail` (never fake a proof).
   - **Module naming:** `V_<slug>.lean` ONLY for `kind == "value"`; `P_<slug>.lean` for `prove`/`refute`.
   - **Lean acceptance rules:**
     - Size `< 512 KiB`.
     - Only imports listed in `row["imports"]` (plus `Mathlib`).
     - No `sorry`, `native_decide`, `axiom`, or disallowed `set_option`.
     - Avoid literal `sorry`/`native_decide` even inside `--` comments.
     - Exact theorem statement match against `row["template"]` (`@@VALUE@@` substituted with `k`).
   - **Native builds:** Put compile commands in `solver.json` `"build": ["sh", "-c", "clang++ -O3 ... -o mybin"]`. Set `"priority"` (10=instant, 25=fast, 50=medium, 85=slow) and realistic `"timeout_s"` (25–90s).

4. **Verify locally (full gate: match + run + prelint + statement/import check + Lean):**
   ```bash
   ./zama test-solver <name> --row tests/fixtures/sample_<name>.json
   ```
   Use `--no-lean` for a 1-second smoke loop while iterating; always pass full Lean before shipping.

5. **Plug into live Zama & sync fleet:**
   - Live `zama watch` auto-discovers `solvers/<name>/solver.json` and builds missing binaries on the next poll (4s).
   - If using Mac Air fleet, sync solvers and rebuild on Air: `./zama fleet --sync` (or `rsync` + `make build`).
   - Run `python3 -m unittest discover -s tests -q` before committing.

## Heavy Milestone Mode & Single-Proof Shipping

- **Heavy triage & race:** Run `./zama triage --heavy --once` (writes isolated `runs/waves_heavy.{txt,json}` without clobbering `runs/waves.{txt,json}`) or set `ZAMA_MODE=heavy` / `ZAMA_MIN_POINTS=10000` in `.env`, and run `./zama race --heavy` (`--balanced` overrides `ZAMA_MODE=heavy`; `--min-points 0` clears the threshold) to prioritize `>= 10,000`-pt milestones strictly by points DESC.
- **Remote direct Lean verify & remote compute dispatch (isolated overlay `.olean` cache, zero git mutation):**
  ```bash
  ./zama verify <UNIT_ID> <PATH.lean> --standalone --remote
  ./zama fleet --exec "<cmd>" [--timeout 300]
  ```
- **One-command fail-closed single-proof ship (authoritative `/desk/row` + targeted GitHub open-PR search -> prelint/imports/statement + `V_*`/`--k` check -> local/remote Lean with overlay cache -> post-verify re-check -> lease + PR + ledger; exits `2` on `[SKIP]`):**
  ```bash
  ./zama ship-proof <UNIT_ID> <PATH.lean> [--remote-lean] [--k <VAL>] [--dry-run]
  ```
- **Read-Prior-Art Gate (before coding any solver/SAT encoder):** Read exact theorem definitions under `<PNP_REPO>/lean/PEqualNP/Defs/` + `Library/` and 1–2 recent merged proofs in that family (`Outside/`). Never run recursive `grep -rn` over `Outside/` (use `ls` + targeted reads); see `docs/RULES.md` Rules 13–20 and the 2026-12-04 14.4k dead-end registry in `docs/FIELD_NOTES.md`.
- **Lean Mathlib fallback:** If local `~/pnp/lean` lacks Mathlib `.olean`s, run verification directly via `--remote` / `--remote-lean` (Air M5), never in repeated local retries.

## Key Paths

- `solvers/*/solver.json` — registered solver plugins (`priority`, `timeout_s`, `match_regex`, `command`, `build`).
- `templates/lean/INDEX.md` & `templates/engines/INDEX.md` — reusable Lean templates and C++ search engines.
- `runs/waves.txt` & `runs/triage/<wh>/` — live wave radar, rival PRs, and dossiers.
- `docs/RULES.md` — operational invariants (Rules 1–20: P-core `launchd`, 429 cache, `pnp.sh`, heavy-campaign calibration & Lean gates).
- Never commit `.env` or `solvers/value6/found/`.
