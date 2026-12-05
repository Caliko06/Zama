# race/: the L-lib first-PR lane & parallel fast-blaster (reference copy)

Synced 2026-12-05 (fastpr, llmprove) and 2026-12-03 from `pequalnp-auto/pipeline` (1:1 parity for `fastpr.py`, `llmprove.py`, and `fastblast.py`). These files expect that layout (`llm_q/`, `~/pnp-slots/s3/lean` or canonical `~/pnp-cal/lean`, `gh auth`, the `Caliko06` fork); they do not run from this folder as is.

## 2026-12-03 upgrades synced here
- **`fastblast.py`:** Reusable parallel Air/Mini wave blaster (`python3 fastblast.py <family> [--limit N] [--workers W] [--where air|mini] [--order pts|asc|desc] [--dry-run]`), using REST open-PR snapshot + direct `lean -j 1 -M 4500` + `fastpr.open_pr()` + `families.load_auto_families()`.
- **`llmprove.py`:** Direct `lean -j 1 -M 4500` with cached canonical `LEAN_PATH` (4.8x faster on Mini, 1.0-1.6 s warm on Air, saves 689 MB/worker); 5 s REST open-PR `rival_pr()` cache (eliminates GraphQL `search` 30/min false `RIVAL`s); unified `403 secondary rate` cooldown handling; removed dead Claude profiles.
- **`fastpr.py`:** Persistent HTTP/1.1 keep-alive connection, `0.8 s` serialized pull lock, 60 s `403 secondary rate` cooldown, automatic `401` token refresh, `409`/5xx retry.

## 2026-12-03 evening sync
- **`predict_next.py`:** four-signal next-wave radar (new core Lean lemmas, staged desk units, stalled twin waves, parameter frontiers); marks each predicted wave READY_SOLVER or NEEDS_PRE_SOLVER against `families.py`.
- **`autostealth.py`:** once the batch is drained (empty inbox, no generators, no PR for 6 min, 8 min grace) it switches the pipeline to stealth (0% CPU/API). It never switches it back on: only the operator does, from the TUI.
- **`families.py`:** Shipping's family registry (40 families) that `fastblast.py` and `predict_next.py` import; `PNP_SOL` points it at the generators directory.
- **`llmprove.py` / `fastblast.py`:** honour a `SLEEPING` file; the second Mac is `PNP_AIR_HOST` (ssh host or `~/.ssh/config` alias), no hardcoded address.

## L-lib race lane (llmprove) — what wins and why (measured 2026-12-03)

L-lib is ~90% of merges (205 of 223/h). Rule that decides it: **the merged PR is the first PR** (354/357 units, leased or
not; ovolee37 merged 63 unleased). The lease adds points, not merges. So the only metric is posted -> our PR.

```
data.pequalnp.com feed  --lemma_proposed L-lib-N (35-55 s after posting)-->  llmprove propwatch: /desk/next?gap=N (lease)
desk next?kind=prove&level=solid|warmup every 10 s  ------------------------>  llmprove front (catches what propwatch missed)
desk board every 15 s (~2 min stale)  --------------------------------------->  llmprove backlog (unleased fallback)
     each unit -> rival PR check (gh search) -> closed `let` statement: `decide +kernel` -> fastpr (ref premade, contents PUT,
     pull; ~4-7 s) -> rival check again right before the pull -> Lean check AFTER the PR; a failing PR is closed (0 so far)
lanewatch.py (launchd 120 s) -> alert.txt (lane stalled / desk budget eaten) + rivals.txt (rivals.py, 30 min) -> Shipping
```

| Fact (source) | Consequence |
|---|---|
| board, `/desk/row`, `/desk/step`, `next` show a unit ~150 s after `posted_at` (L-lib-9185: 134 s) | never race from them |
| feed shows ids 35-55 s after posting, sometimes 10 min after proposal (L-lib-9848: first PR at +62 s) | propwatch, pending 30 min |
| lease answer carries the statement | no row wait when leased |
| ids are NOT posted in order; `next?gap=` of an unposted or held id both say "not open" | no sequential probing |
| `address_per_minute` is per IP (Mini + Air + every daemon) | board polling >= 10 s; `PROPWATCH_RATE` in llmprove.log = budget eaten |
| capacity 1230 leases, we hold ~20 | lease freely; release what we do not prove (work() does) |
| statements with `match ` / `let (` are rejected by the checker (aux decls) | skipped |
| GitHub `git/trees` with `base_tree` timed out (4/9 sends) | fastpr uses ref + contents PUT + pull |

Re-measure before changing the lane (read-only, ~2 min each):
`python3 racestats.py share 2026-12-03T16:30:00Z 2026-12-03T17:15:00Z` and `python3 racestats.py lag <first L-lib id> <last L-lib id> <ISO since>`.
OPEN PROBLEM (18:00-18:10Z, lag 9840..9999): first PRs ovolee37 39, foudress 29, grayboywilliams 15, us 2. propwatch logged
232 PROPOSED and 2 EARLY_LEASE (both first, +62 s): it polled the oldest ids, already held. Since 12:11 local it polls the
newest-seen ids, 8 tries each; re-run `lag` on ids after 9900 to see if that moved. Merged/1h at 18:09Z: us #3 of 13 (42).
`pipeline/alert.txt` says one of: `llmprove is not running`, `... sent 0 PRs in 15 min`, `desk per-minute budget eaten`,
`family generating nothing: <fam> 0/<n>`; empty = fine. `rivals.txt` = last hour's merged ranking.
Services: `launchd/local.pnp-llmprove.plist` (KeepAlive), `launchd/local.pnp-lanewatch.plist` (StartInterval 120: `-` pid in
`launchctl list` is normal). Restart llmprove: `kill $(pgrep -f '^/opt/homebrew.*Python -I llmprove.py')` (anchor the pattern:
an unanchored one also kills the shell running it); launchd brings it back in ~20 s.

Dead ends (do not retry without new evidence): sequential `/desk/step` probing (nextlane: lag + rate budget, retired);
plain SAT exact synthesis for optimal6 (timed out 100 s, cgp6_fast finds it in 0.1 s); `cgp6_notcap` for "at most 1/2 NOT"
units (misses in 30-60 s); transplanting King-ty's optimal proofs (the witness is per table); foud6 HARD (OWNER stopped it).
Other families this session: `optimal6` (sol/optgen.py: ONE depth-5 unit verified, 0.85 s + Lean pass; in production 0/109,
every depth-4 and NOT-bounded unit GEN_FAILs: cgp6_fast finds the minimum size at a larger depth, so it needs a depth-aware
search (depth-bounded kissat on L-meta-135965, N=8 D=4: no answer in 80 s, UNKNOWN whether UNSAT or slow);
never trust a generator on one unit, read `grep optimal6 famfeed.log | grep -c INBOX` first), `sol/transplant.py` (rival proof onto our
statement; Kempe wave passes Lean).
