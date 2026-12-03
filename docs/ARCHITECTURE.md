# Zama Architecture

Deterministic, zero-AI-capable Lean 4 proof pipeline for `pequalnp.com`. All core solving, verification, staging, and PR submission run with standard Python 3 + C/C++20 + Lean 4 + `tools/pnp.sh` and no external AI dependency.

## 1. Three-Stage Decoupled Pipeline (`zama_core/race.py`)

```
/desk/board (12s poll)
   |  fresh -> offerable -> lowest value_max -> highest points
   v
[ solve_q ]  PriorityQueue (bounded backpressure: max(3*workers, 12))
   |  N solve workers (local or hashed FleetNode); prelint_lean (<1 ms) + size <= 524,288 B
   v
[ lean_q ]   PriorityQueue (FastFirst: smallest .lean byte size first)
   |  lean_slots workers (default 1 on 16 GB; 240 s timeout); two-gate rival-PR check
   +---> if live & age > ZAMA_STAGE_HOURS (>0):
   |        write runs/staged/<solver>/<unit_id>/{proof.lean,row.json,meta.json}
   |        ledger unit state = STAGED (flushed later via `./zama flush`)
   v
[ submit_q ] Queue (round-robin across all local + remote submit lanes)
   |  UpstreamBridge / RemoteSubmitBridge: clean main -> lease/value -> check -> submit
   v
GitHub PR + SQLite ledger (SUBMITTED / PR_EXISTS)
```

- **Crash recovery**: on startup `Ledger.recover_stale_units()` re-queues interrupted `QUEUED_SUBMIT` jobs directly into `submit_q` and resets stale active units.
- **No-thrash failure cache**: `SolverRetryTracker` tracks solver source mtime/digest; failed `(unit_id, solver)` pairs are skipped until the solver is edited or rebuilt.

## 2. Mini + Air Topology (9 Submit Lanes)

- **Mac Mini (coordinator + local lanes)**: runs `zama watch --submit` (single-instance `flock` on `runs/.supervisor.lock`), polls `/desk/board`, runs `solve_q` and `lean_q`, and dispatches local submits across `ZAMA_SLOTS` (e.g., 4 isolated `pequalnp` clones under `~/pnp-slots/s*`, gated by a shared `lean_sem` so local Lean never OOMs).
- **MacBook Air (remote solve + submit lanes)**: listed in `ZAMA_FLEET` (e.g. `local:1,user@air:4`) for deterministic hash-partitioned remote solving (`select_node` + `FleetHealth` 60 s failure cooldown), plus `ZAMA_AIR_SLOTS` (e.g., 5 isolated clones `~/pnp-cal*`) wrapped as `RemoteSubmitBridge` lanes with independent remote CPU/RAM.
- **Total**: `4 local + 5 remote = 9` concurrent submit lanes (`n_submit = max(n_submit, len(slot_bridges))`), shared by both live `race` and burst `./zama flush`.

## 3. `SolverRegistry` Plugin Contract (`zama_core/registry.py`)

Every plugin lives in `solvers/<name>/solver.json` and is auto-discovered, sorted by `(priority, name)`:

```json
{
  "name": "value6",
  "family": "value6",
  "match_regex": "HasCircuitSize 6",
  "command": ["python3", "solve.py", "{row_json}", "{out_dir}"],
  "build": ["c++", "-O3", "-std=c++20", "-o", "cgp6_fast", "cgp6_fast.cpp"],
  "timeout_s": 120,
  "priority": 100
}
```

- **Contract**: exit `0` and print `OK <lean_path>` (or `OK <lean_path> k=<val>` for `value` units).
- **Validation**: `prelint_lean()` checks forbidden tokens (`sorry`, `native_decide`, bad imports) across the entire file including comments, checks byte size `< 524,288`, and verifies statement match before Lean runs.
- **Hot-routing**: `runs/auto_waves.json` adds regex -> existing solver routes discovered by `autoprobe` without restarting.

## 4. SQLite Ledger Schema (`zama_core/ledger.py`, WAL mode)

| Table | Primary Key | Role |
|---|---|---|
| `receipts` | `id` (`UNIQUE` on stmt/solver/provider/status/proof/reason) | Append-only deduplicated audit log (`verified`, `submitted`, `staged`, `lint_fail`, `lean_fail`, `solver_fail`, `no_solver`). Exportable/importable as portable JSONL (`./zama export` / `import`). |
| `units` | `unit_id` | Live state machine (`SOLVING`, `QUEUED_LEAN`, `STAGED`, `QUEUED_SUBMIT`, `SUBMITTED`, `PR_EXISTS`, etc.), solver digest, attempts, retry timestamp. |
| `waves` | `wave_hash` | Board wave classification, open count, matched solver, `solver_mtime`. |
| `nodes` | `name` | Fleet node health, `down_until` cooldown, `last_error`. |

## 5. Architecture Decision Records (ADRs)

1. **`launchd` on Apple Silicon P-cores (`templates/overnight/local.zama-ship.plist`)**: Processes launched from background/agent shells inherit Background QoS (`nice 5`) and pin to E-cores, making Lean 4 checks **5× slower**. Running under `launchd` with `caffeinate -is` keeps normal QoS on P-cores, prevents sleep, and auto-restarts on crash (`ThrottleInterval=60`). Never `pkill` the wrapper (macOS SIGTERMs the entire process group).
2. **Single-fetcher `runs/board_cache.json`**: Independent polling from `race`, `autoprobe`, and `triage` triggered `pequalnp.com` HTTP `429 address_per_minute`, blocking `pnp.sh next`. Only `race.py` polls `/desk/board` (every 12 s) and writes `runs/board_cache.json` atomically; `autoprobe` and `triage` read the cache (45–60 s TTL) with zero extra desk HTTP traffic.
3. **Base64 Python payloads over muxed SSH (`zama_core/fleet.py`)**: `FleetNode` uses `ControlMaster=auto`, `ControlPersist=300`, and `ZAMA_SSH_KEY`, piping base64-encoded JSON (`row_b64` / `lean_b64`) into `python3 -c 'import base64; exec(...)'`. This eliminates shell-quoting bugs, avoids `scp` round-trips, and reuses persistent SSH tunnels across 9 lanes.
4. **`ZAMA_STAGE_HOURS` backlog staging**: Old HARD backlog units can consume submit lanes while fresh high-value waves drop. Units older than `ZAMA_STAGE_HOURS` that pass local Lean verification are saved under `runs/staged/` (`STAGED`) so live lanes stay free for fresh waves, then burst-submitted later via `./zama flush` across all Mini+Air lanes.
