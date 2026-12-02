# Contributing to Zama

Thank you for contributing to Zama. This repository is designed to stay **dependency-free** (Python 3.10+ standard library + C++20 for native solvers), reproducible, and easy to verify independently.

## 1. Local Setup

```bash
git clone https://github.com/Caliko06/Zama.git
cd Zama
make init          # creates .env from .env.example (edit PNP_REPO and PNP_HANDLE)
make build         # compiles all C++20 solvers under solvers/
make test          # runs the full unittest suite
make doctor        # verifies python3, c++, lake, gh, and upstream repo
```

## 2. Architecture Overview

| Module | Responsibility |
|---|---|
| `zama` | Unified CLI entry point (`init`, `doctor`, `solvers`, `run`, `verify`, `race`, `autoprobe`, `distill`, `watch`, `ship`, `ui`, `ledger`, `export`, `import`) |
| `zama_core/config.py` | `.env` and environment variable loader |
| `zama_core/registry.py` | Auto-discovers `solvers/*/solver.json` and hot-reloads `runs/auto_waves.json` |
| `zama_core/upstream.py` | Thin wrapper around `<PNP_REPO>/tools/pnp.sh`, local pre-lint, and transient GitHub push retry |
| `zama_core/runner.py` | Sequential hybrid loop (deterministic solver -> optional AI fallback -> Lean -> ledger) |
| `zama_core/race.py` | Parallel board scanner, claimed-PR filter, bounded Lean/submit semaphores, live event stream |
| `zama_core/autoprobe.py` | Zero-day wave hunter: probes uncovered waves in isolated dirs, checks exact statement/imports/Lean, hot-registers matches |
| `zama_core/distill.py` | AI-assisted solver synthesizer for genuinely novel families |
| `zama_core/watch.py` | Portable process supervisor + Lean RSS/timeout guard (macOS & Linux) |
| `zama_core/tui.py` | Zero-dependency curses dashboard with automatic stale-row expiry (150s) |
| `zama_core/ledger.py` | Deduplicated SQLite receipt store + portable JSONL export/import |

## 3. Adding a Deterministic Solver Plugin

1. Create a folder `solvers/<name>/` containing:
   - `solver.json` manifest:
     ```json
     {
       "name": "my_solver",
       "family": "L-meta-example",
       "description": "One-line summary of the family and algorithm",
       "match_regex": "Regex matching the theorem statement or title",
       "build": [],
       "command": ["python3", "solve.py", "{row}", "{out_dir}"],
       "timeout_s": 60
     }
     ```
   - `solve.py` (Python 3 stdlib only) that reads `<row.json>`, writes one `.lean` file inside `<out_dir>`, and prints `OK <path>` on stdout (or exits non-zero with a short reason on stderr).
   - Optional C++20 source with a portable `build` command (e.g. `["c++", "-O3", "-std=c++20", "solver.cpp", "-o", "solver"]`). Add the compiled binary path to `.gitignore` — never commit compiled binaries.
2. Add a small test fixture under `tests/fixtures/` and a test in `tests/test_zama.py` verifying:
   - `SolverRegistry` discovers and matches your solver.
   - The generated `.lean` passes `prelint_lean` (and `check_statement_match`).
3. Verify locally with:
   ```bash
   make build && make test
   ./zama verify <unit_id> <path/to/generated.lean> --standalone
   ```

## 4. Lean 4 Compliance Rules (Enforced by `prelint_lean`)

- File size `< 512 KiB` (`524,288` bytes), valid UTF-8.
- No `sorry`, no `native_decide`, no disallowed `import` modifiers (`public`, `meta`, `module`), no `import` after the top import block.
- Only the 4 upstream limit options are allowed, and always scoped with `in`:
  `maxHeartbeats`, `maxRecDepth`, `synthInstance.maxHeartbeats`, `synthInstance.maxSize`.

## 5. Pull Request Checklist

- [ ] No external Python dependencies introduced (stdlib only).
- [ ] No compiled binaries, `.env`, `runs/`, or `ledger.sqlite` committed.
- [ ] `make build && make test` passes cleanly.
- [ ] README/docs updated if CLI flags or solver manifests changed.
