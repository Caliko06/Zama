# Zama

**Open-source, model-agnostic Lean 4 theorem-proving harness for [pequalnp.com](https://pequalnp.com).**

Reproducible formal verification, zero-token deterministic solvers, pluggable AI agents (`ollama`, `openai`, `claude`, `codex`), and a verifiable research ledger for collaborative mathematical discovery.

---

## What is Zama? (ELI5 + Engineer Hybrid)

Imagine thousands of people trying to solve a giant math puzzle (P vs NP) made of tiny Lean 4 theorems on [pequalnp.com](https://pequalnp.com). Every puzzle piece only counts if Lean 4's mathematical referee checks it and says "100% valid."

Today, most automated setups are fragile personal scripts tied to one laptop, one paid AI model, and throwaway logs, so researchers end up repeating the same dead ends.

**Zama turns that into a clean, shared workbench anyone can run in 3 minutes:**

1. **Fast math tools first (0 tokens):** Before calling any AI, Zama checks if a deterministic C++/Python solver in `solvers/` already knows how to crack that theorem family.
2. **Any AI model second (no lock-in):** Only when a theorem is new or stuck does Zama call your chosen provider (local Ollama, OpenAI-compatible API, Claude CLI, or Codex CLI) to explore and distill a new solver.
3. **One official referee:** Zama never duplicates upstream checks. It delegates directly to `pequalnp`'s official `tools/pnp.sh` and Lean 4 toolchain (`CONTRIBUTING.md` rules enforced locally before Lean even starts).
4. **Shared memory of wins *and* dead ends:** Every attempt—whether a verified proof or a failed hypothesis—is hashed (SHA-256) into a local SQLite ledger and exported as portable JSONL so other researchers don't waste compute repeating failed ideas.

---

## Why Zama?

- **Portable & dependency-free:** Python 3 standard library only. Works on macOS and Linux with zero cloud lock-in.
- **Upstream-native:** Wraps `<PNP_REPO>/tools/pnp.sh` (`setup`, `next`, `check`, `submit`, `release`) instead of reinventing infrastructure.
- **Drop-in solver plugins:** Add a folder under `solvers/<name>/` with a `solver.json` manifest; Zama auto-discovers, builds, pre-lints, and verifies it.
- **Verifiable collective intelligence:** Export `receipts.jsonl`, share it with peers, and import theirs with automatic deduplication by statement + proof hash.

---

## Quickstart (3 minutes)

1. **Clone your fork of `pequalnp` and set up Lean 4 once:**
   ```bash
   git clone https://github.com/<you>/pequalnp ../pequalnp
   (cd ../pequalnp && tools/pnp.sh setup)
   ```
2. **Initialize Zama and verify your environment:**
   ```bash
   ./zama init
   # edit .env to set PNP_REPO and PNP_HANDLE
   ./zama doctor
   ```
3. **Build native solvers and list registered families:**
   ```bash
   ./zama solvers --build
   ./zama solvers
   ```
4. **Run a local reproducible Lean 4 check on the included fixture (no desk lease needed):**
   ```bash
   ./zama run --row tests/fixtures/sample_notcover6.json
   ```
5. **Launch the full Shipping stack in 1 command (parallel race + auto-distiller + watchdog/Lean guard + live TUI):**
   ```bash
   ./zama ship                  # or `./zama shipping` (dry-run by default)
   ./zama ship --submit         # full autonomous mode with PR submission
   ```
6. **Or run individual subsystems separately:**
   ```bash
   ./zama race --workers 6 --lean-slots 3 --once   # parallel board race (skips claimed PRs)
   ./zama distill --once                           # detect unknown families & synthesize Lean-verified solvers
   ./zama watch --guard-only --dry-run             # watchdog + Lean RSS/timeout guard
   ./zama ui                                       # live curses TUI dashboard
   ./zama run --once                               # single sequential tools/pnp.sh next cycle
   ```
7. **Inspect or share your verifiable research ledger:**
   ```bash
   ./zama ledger
   ./zama export receipts.jsonl
   ./zama import peer_receipts.jsonl
   ```

### Included Deterministic Solvers (10 families)

| Solver | Type | Target family |
|---|---|---|
| `notcover6` | Python | 6-bit subcube non-coverability (pigeonhole clique + LP dual) |
| `cover6` | Python | 6-bit exact minimum axis-aligned subcube cover |
| `foud6` | C++20 + Lean | 6x6 circuits with at most 1 NOT gate (compact bitLane DAG) |
| `sixl` | C++20 + Lean | 6x6 monotone one-active-row-and-column (LiveL+gkey DAG) |
| `onerow` | C++20 + Lean | 5x5 one-active-row-and-column exact circuit size |
| `onerowl` | C++20 + Lean | 5x5 one-active-row-and-column LiveL+gkey (k=2..12) |
| `andcount` | Python + Lean | Partial-function AND-gate lower bounds via MIS |
| `oneside` | Python + Lean | One-a-side bipartite graph AND/OR lower bounds via induced P4 |
| `twolit` | Python + Lean | Two-literal monotone function refute certificates |
| `hull` | Python | Affine hull modulo *k* decision & certificates |

---

## Architecture

```text
pequalnp.com (tools/pnp.sh)
        │
        ▼
  ┌───────────┐    match?    ┌──────────────────────────────┐
  │   Zama    │ ─── yes ───▶ │ Deterministic Solvers (0 tok)│
  │  Runner   │              │  solvers/notcover6, foud6... │
  └───────────┘              └──────────────┬───────────────┘
        │ no / fail                         │
        ▼                                   ▼
  ┌─────────────────────────┐      ┌────────────────────────┐
  │ Model-Agnostic Adapters │ ───▶ │ Pre-Lint + Lean 4 Check│
  │ ollama · openai · cli   │      └───────────┬────────────┘
  └─────────────────────────┘                  │
                                               ▼
                                   ┌────────────────────────┐
                                   │  SQLite + JSONL Ledger │
                                   │ (proofs & dead ends)   │
                                   └────────────────────────┘
```

---

## Adding a Deterministic Solver

Create `solvers/<name>/solver.json`:

```json
{
  "name": "my_solver",
  "family": "example-family",
  "description": "Deterministic solver for example-family",
  "match_regex": "Lean pattern matching the target statement",
  "build": ["c++", "-O3", "-std=c++20", "solver.cpp", "-o", "solver"],
  "command": ["python3", "solve.py", "{row}", "{out_dir}"],
  "timeout_s": 60
}
```

**Contract:** write one `.lean` file into `{out_dir}` and print `OK <path>` to stdout (or exit non-zero with a short reason on stderr).

---

## Model-Agnostic AI Fallback

Configure `ZAMA_AI_PROVIDERS` in `.env` in priority order (leave empty for 100% deterministic mode):

- `ollama` — local models via `OLLAMA_HOST` and `OLLAMA_MODEL`
- `openai` — any OpenAI-compatible API (vLLM, LM Studio, OpenRouter, OpenAI) via `OPENAI_BASE_URL`, `OPENAI_API_KEY`, `OPENAI_MODEL`
- `claude` — local `claude` CLI
- `codex` — local `codex` CLI

---

## Independent Verification & Tests

```bash
python3 -m unittest discover -s tests -v
./zama verify <unit_id> <path/to/proof.lean> --standalone
```

---

## License

MIT — see [LICENSE](LICENSE).

---

*Keywords: Lean 4, formal verification, automated theorem proving, P vs NP, pequalnp, open-source math research, model-agnostic AI agents, reproducible science, deterministic solvers.*
