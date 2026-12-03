# Zama — Autonomous Lean 4 Proof Engine & Autopilot for pequalnp.com (P vs NP)

[![CI](https://github.com/Caliko06/Zama/actions/workflows/ci.yml/badge.svg)](https://github.com/Caliko06/Zama/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/Caliko06/Zama?sort=semver)](https://github.com/Caliko06/Zama/releases)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)](https://www.python.org/)
[![Lean 4](https://img.shields.io/badge/Lean-4-5C4EE5.svg)](https://lean-lang.org/)
[![Dependencies: Zero](https://img.shields.io/badge/dependencies-zero-brightgreen.svg)](pyproject.toml)

**Zama automatically finds, proves, verifies, and submits Lean 4 mathematical proofs to [pequalnp.com](https://pequalnp.com) (the open collaborative P vs NP project) — running unattended all night at $0 in AI token cost.**

Instead of paying an LLM to guess Lean 4 tactics one theorem at a time, Zama pairs **12 native C/C++20 and Python circuit-complexity solvers** with **reusable Lean 4 proof templates**, checks every proof locally with the official Lean 4 kernel, prevents duplicate GitHub PRs, and only wakes an optional AI model (`Ollama`, `OpenAI`, `Claude`, or `Codex`) when a genuinely new theorem family appears.

---

## What Is Zama and What Does It Do?

[pequalnp.com](https://pequalnp.com) breaks P vs NP Boolean circuit lower-bound research into small, independently verifiable Lean 4 theorems. Contributors earn merges by submitting valid Lean 4 proofs via GitHub pull requests.

**Zama automates the entire loop from open problem to merged PR:**

1. **Scans the live board** on `pequalnp.com` and skips any theorem that already has an open or merged PR on GitHub.
2. **Proves theorems in milliseconds (0 tokens)** using deterministic C/C++20 solvers and pre-verified Lean 4 proof templates (`value6`, `value7`, `foud6`, `sixl`, `notcover6`, and 7 more).
3. **Auto-adapts to new waves** by probing newly dropped theorem families against existing solvers and hot-registering matches without restarting.
4. **Verifies every proof locally** with a 0.1 ms linter (`< 512 KiB`, no `sorry`, no `native_decide`, exact theorem signature) followed by the official Lean 4 kernel (`tools/pnp.sh`).
5. **Submits clean PRs & stays alive all night** using `flock` single-instance supervision, `caffeinate` on macOS, automatic `.git/index.lock` / hung-worker recovery, and an optional live terminal dashboard.

---

## Why Zama? (Mechanical Solvers First, AI Second)

| Capability | Pure LLM Agent | Zama |
|---|---|---|
| **Speed on 10 hard 6-input circuit theorems** | Minutes to timeouts | **10.6 s total** (47.2× faster than SAT baseline) |
| **Token cost on known theorem families** | High (every theorem = new prompt) | **$0 / 0 tokens** (native C/C++20 + Lean templates) |
| **Proof correctness** | Often fails Lean type-checking | **100% locally Lean 4 kernel-verified** before PR |
| **Duplicate PRs** | Common under parallel runs | **Blocked** by two-gate live GitHub + desk guard |
| **Overnight unattended runs** | Stalls on locks, sleep, or rate limits | **Self-healing** (`stuckguard`, `caffeinate`, `launchd`/`systemd`) |
| **AI provider lock-in** | Tied to one vendor | **Optional & model-agnostic** (`Ollama`, `OpenAI`, `Claude`, `Codex`) |

---

## Who Is Zama For?

- **`pequalnp.com` contributors** who want to go from zero to verified, merged Lean 4 PRs in 3 minutes — on a single Mac/Linux machine or across an SSH fleet.
- **Lean 4 & formal verification engineers** looking for reusable kernel-checked Boolean circuit lower-bound templates (`LowU`, `ExactFront`, `bitLane` DAGs, `noptNB`, `rootFree_split`).
- **AI + math researchers** who want a reproducible, zero-dependency harness where deterministic math engines handle bulk proving and LLMs are reserved for discovering new solver families.

---

## Quickstart (3 Minutes)

1. **Clone your fork of `pequalnp` and set up Lean 4 once:**
   ```bash
   git clone https://github.com/<you>/pequalnp ../pequalnp
   (cd ../pequalnp && tools/pnp.sh setup)
   ```
2. **Initialize Zama, compile native solvers, and verify your setup:**
   ```bash
   make init          # creates .env from .env.example — set PNP_REPO and PNP_HANDLE
   make build         # compiles all native C/C++20 solvers under solvers/
   make test          # runs the full 50-test unit & integration suite
   make bench         # runs the reproducible 10-unit value6 benchmark (~10.6s)
   make doctor        # checks python3, c++, lake, gh, upstream repo, and solvers
   ```
3. **Run a local Lean 4 verification on the included fixture (no account or lease needed):**
   ```bash
   make verify-fixture
   ```
4. **Launch the full autonomous stack in one command:**
   ```bash
   ./zama ship                  # dry-run + live TUI (verifies locally, no PRs)
   ./zama ship --submit         # live autonomous mode (verifies + opens PRs)
   ./zama ship --submit --detach # unattended overnight mode (auto-caffeinate on macOS)
   ```
5. **Control or inspect anytime:**
   ```bash
   ./zama ui                    # attach live terminal dashboard (or --snapshot)
   ./zama stealth on|off        # pause/resume proving while monitors stay active
   ./zama vigia --once          # check board status and new waves
   ./zama fleet                 # check single-machine vs multi-node SSH fleet
   ./zama stop                  # stop detached supervisor cleanly
   ```

---

## How It Works (Zero to Merged PRs)

```text
pequalnp.com (/desk/board + tools/pnp.sh)
        │
        ├──▶ Autoprobe (tests new waves) ──▶ runs/auto_waves.json (hot-reloaded)
        ▼
  ┌───────────┐    match?    ┌──────────────────────────────┐
  │   Zama    │ ─── yes ───▶ │ Deterministic Solvers (0 tok)│
  │Race/Runner│              │  C/C++20 + Lean 4 Templates  │
  └───────────┘              └──────────────┬───────────────┘
        │ novel family                      │
        ▼                                   ▼
  ┌─────────────────────────┐      ┌────────────────────────┐
  │ Optional AI Fallback    │ ───▶ │ 0.1ms Pre-Lint +       │
  │ Ollama · OpenAI · CLI   │      │ Official Lean 4 Kernel │
  └─────────────────────────┘      └───────────┬────────────┘
                                               ▼
                                   ┌────────────────────────┐
                                   │ Zero-Dup PR Guard +    │
                                   │ Submit + SQLite Ledger │
                                   └────────────────────────┘
```

---

## Included Deterministic Solvers (17 Plugins)

| Solver | Stack | Theorem Family |
|---|---|---|
| `value6` | C/C++17 + Python + Lean | 6-input exact AND/OR/NOT circuit size (`HasCircuitSize 6`): LB-first `lowu_gen` + multi-thread `cgp6_fast` + `v6front` chunked-BFS (`k=12..14`) + `gen10_dev` fallback |
| `value7` | C + Python + Lean | 7-input exact AND/OR/NOT circuit size (`HasCircuitSize 7`, `u128` CGP + cut oracle) |
| `foud6` | C++20 + Lean | 6×6 circuits (`≤1 NOT`, `≤2 NOT`, or unrestricted NOT) via `foud6` → `foud6nb` → `foud6split` cascade |
| `notcover6` | Python | 6-bit subcube non-coverability (pigeonhole clique + LP dual) |
| `cover6` | Python | 6-bit exact minimum axis-aligned subcube cover |
| `sixl` | C++20 + Lean | 6×6 monotone one-active-row-and-column (`LiveL+gkey` DAG) |
| `onerow` | C++20 + Lean | 5×5 one-active-row-and-column exact circuit size |
| `onerowl` | C++20 + Lean | 5×5 one-active-row-and-column `LiveL+gkey` (`k=2..12`) |
| `andcount` | Python + Lean | Partial-function AND-gate lower bounds via MIS |
| `oneside` | Python + Lean | One-a-side bipartite graph AND/OR lower bounds via induced P4 |
| `twolit` | Python + Lean | Two-literal monotone function refute certificates |
| `hull` | Python | Affine hull modulo *k* decision & certificates |
| `sixrow` | C++17 + Python + Lean | 6×6 monotone one-active-row-and-column value (homomorphic projection + BST DAG) |
| `sixub` | Python + Lean | 6-input AND/OR/NOT circuit upper bound via `cgp6_fast` |
| `inc7` | C + Lean-compiled C + Python | Increasing 7-input function circuit size (gate elimination + monotone CGP + native kids search) |
| `onenot8` | Python (external `ZAMA_ONEGEN`) | 8-vertex edge function, one NOT saves nothing |
| `t2b` | Python (external `ZAMA_T2GEN`) | Table 2 monotone 6-input prove |

---

## Measured Benchmark (`value6` / `HasCircuitSize 6`)

Reproducible 10-unit benchmark from wave `e2c6b99338` (`benchmarks/corpus_value6.json`):

```bash
make bench                                      # solve + pre-lint all 10 units (~10.6s)
./zama bench --lean ../pequalnp-proofs/lean     # also run independent Lean 4 kernel checks
```

Measured on Apple M4 against the pre-refactor SAT (`kissat` + unpatched `gen10`) baseline:

- **Solved + pre-linted:** **10/10** (baseline: **0/10**)
- **Total wall time:** **10.6 s** vs **501.1 s** baseline (**47.2× faster**, and 3.5× faster than Zama v1.2's 37.5 s)
- **Typical per-unit generation time:** **0.04–0.43 s** on 9 of 10 units via LB-first `lowu_gen` + multi-threaded `cgp6_fast`
- **Independent Lean 4 kernel checks (`lake env lean`, `rc=0`):** verified on `L-meta-125881` (`16.2 s`), `L-meta-125860` (`11.6 s`), and `L-meta-125861` (`24.9 s`).

---

## Overnight Unattended Operation

Zama is built to run unattended all night without babysitting:

- **One-command detached mode:** `./zama ship --submit --detach` acquires an exclusive `flock` (`runs/.supervisor.lock`) and automatically wraps `zama watch` with `caffeinate -is` on macOS so your machine never sleeps mid-run.
- **Built-in mechanical self-healing (`watch.py`):** clears stale `.git/index.lock` files (>60 s with no live `git` process), terminates hung `tools/pnp.sh` (>420 s) or runaway solver subprocesses (>240 s), and enforces a scoped `240 s` Lean guard so Zama never touches unrelated processes.
- **OS service templates (`templates/overnight/`):** ready-to-install macOS `launchd` agent (`install-launchd.sh`), Linux `systemd` user service (`zama-ship.service`), and zero-token `night_watch.sh` guardian.

---

## Playbook, Templates, Ledger & Best Practices

- **[Playbook (`docs/PLAYBOOK.md`)](docs/PLAYBOOK.md):** Step-by-step workflow from zero to merged PRs, template-first solver creation, mechanical-first vs agent-second discipline, and overnight operation.
- **[Best Practices (`docs/BEST_PRACTICES.md`)](docs/BEST_PRACTICES.md):** Field-tested lessons from shipping hundreds of PRs (differential rival-PR extraction, generate-before-lease, macOS E-core/QoS pitfall, second-pass escalation, launchd process-group safety).
- **[Persistent Rules (`docs/RULES.md`)](docs/RULES.md):** Engineering invariants extracted from real production failures and bottlenecks.
- **[All 14 Lean 4 Proof Templates (`templates/lean/`)](templates/lean/INDEX.md):** Complete dump of verified Lean 4 proof engines (`lowu_engine`, `v6front_head`, `foud6*`, `six1not*`, `six_livel`, `one_livel`, `onerow_live`, `oneside_p4`, `andcount`).
- **[Reference C++ Engines (`templates/engines/`)](templates/engines/INDEX.md):** Additional standalone C++17 searchers (`cgp6_1not`, `ge_nopt`, `minc6`, `minc6p`, `minc6p2`).
- **[Solver Skeleton (`templates/solver_skeleton/`)](templates/solver_skeleton/):** Copy-and-adapt starter (`solver.json`, `solve.py`, `template.lean`) so you never write a solver from scratch.
- **[Overnight Templates (`templates/overnight/`)](templates/overnight/):** macOS `launchd`, Linux `systemd`, and `night_watch.sh`.
- **[Verifiable Research Ledger & Wave Catalog (`ledger/`)](ledger/README.md):** Exported SHA-256 `receipts.jsonl`, 55 observed waves (`waves.json`), and 212 `pequalnp.com` statement shapes (`shapes.json`).

---

## Model-Agnostic AI Fallback (Optional)

Leave `ZAMA_AI_PROVIDERS` empty in `.env` for **100% deterministic, zero-token mode**. To enable AI fallback only for genuinely new theorem families, set any combination in priority order:

- `ollama` — local models via `OLLAMA_HOST` and `OLLAMA_MODEL`
- `openai` — any OpenAI-compatible API (vLLM, LM Studio, OpenRouter, OpenAI)
- `claude` — local `claude` CLI
- `codex` — local `codex` CLI

---

## FAQ

**Does Zama require paid AI APIs or external Python packages?**
No. Zama uses only the Python 3.10+ standard library and C/C++20. All 12 built-in solvers run locally at $0 / 0 tokens.

**How does Zama guarantee proofs are mathematically valid?**
Every generated `.lean` file passes local pre-linting and exact statement-signature checks, then is independently compiled by the official Lean 4 kernel (`lake env lean` / `tools/pnp.sh check`) before any PR is opened.

**Can I run Zama on one laptop or across multiple machines?**
Both. By default it runs on one machine (`ZAMA_FLEET` empty). To scale across multiple Macs or Linux boxes, set `ZAMA_FLEET="local:2,user@host:4"` in `.env` — unreachable nodes enter cooldown automatically and fall back to local with zero stalls.

**How do I add a solver for a new theorem family?**
Copy `templates/solver_skeleton/` to `solvers/<name>/`, adapt the closest Lean template under `solvers/`, and run `make build && make test`. See [docs/PLAYBOOK.md](docs/PLAYBOOK.md) and [CONTRIBUTING.md](CONTRIBUTING.md).

---

## Contributing & Independent Verification

See [CONTRIBUTING.md](CONTRIBUTING.md) for the solver plugin contract, Lean 4 compliance rules, and PR checklist.

```bash
make build && make test
./zama verify <unit_id> <path/to/proof.lean> --standalone
```

## License

MIT — see [LICENSE](LICENSE).

---

<sub>Keywords: Lean 4 automated theorem prover · pequalnp.com autopilot · P vs NP formal verification · Boolean circuit complexity lower bounds · deterministic C++20 proof generator · zero-dependency Python CLI · overnight Lean 4 PR bot · local LLM theorem proving (Ollama, OpenAI, Claude, Codex) · reproducible open-science ledger.</sub>
