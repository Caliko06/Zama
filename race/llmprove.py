#!/usr/bin/env python3
"""llmprove.py: prove L-lib units with an LLM + Lean loop, leased or not, while no rival PR exists.

OWNER rule (2026-12-03): work any unit while GitHub shows no rival PR; check at start, between rounds and before
sending; a rival PR at any point drops the unit. The lease is priority, not a requirement (ahead sends --unleased).
Half of the merged L-lib rival files are a generic tactic (decide +kernel); the other half are real proofs of
3-346 KB written by LLM agents (pipeline/newfam census). This lane is that second half.

Sources: pipeline/llm_q/<unit>.json (nextlane: listed units, with a lease when we got one) and the board backlog
(L-lib prove units with no PR). Per unit: rival check -> generic tactics -> up to ROUNDS Claude attempts, each
compiled with `lake env lean` (errors fed back) -> pipeline/out/llmprove/<file>.lean -> ahead inbox.
Log: pipeline/llmprove.log. Stop: touch pipeline/STOP.
"""
import concurrent.futures as cf, json, os, re, subprocess, tempfile, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
Q = f"{HERE}/llm_q"; OUT = f"{HERE}/out/llmprove"; DONE = f"{HERE}/llmprove.done"
INBOX = os.path.expanduser("~/pnp-work2/.pnp/race/inbox"); SLOT = os.path.expanduser("~/pnp-slots/s3/lean")
DESK = "https://pequalnp.com/desk"; REPO = "open-goat/pequalnp-proofs"; US = "Caliko06"
WORKERS = int(os.environ.get("LLM_WORKERS", "6")); ROUNDS = int(os.environ.get("LLM_ROUNDS", "4"))
BACKENDS = [os.path.expanduser("~/.claude-profiles/7"), os.path.expanduser("~/.claude-profiles/8")]
MODEL = os.environ.get("LLM_MODEL", "opus")
GENERIC = ["decide +kernel", "decide", "constructor <;> decide +kernel", "intros; decide +kernel", "simp", "norm_num", "omega", "rfl"]
LIMIT = re.compile(r"usage limit|rate limit|limit reached|quota|credit balance", re.I)
os.makedirs(Q, exist_ok=True); os.makedirs(OUT, exist_ok=True)
lock = threading.Lock(); busy = set(); cool = {}
done = set(open(DONE).read().split()) if os.path.exists(DONE) else set()

def log(*a):
    with lock: print(time.strftime("%T"), *a, flush=True)
def curl(path, post=False):
    r = subprocess.run(["curl", "-sS", "-m", "20"] + (["-X", "POST"] if post else []) + [f"{DESK}/{path}"], capture_output=True, text=True)
    try: return json.loads(r.stdout)
    except ValueError: return {}

def rival_pr(u):
    """True when anyone else has a PR for u (open or merged), or the desk row says so. Unknown counts as True (no guessing)."""
    r = subprocess.run(["gh", "api", "graphql", "-f", f'query={{search(query:"repo:{REPO} is:pr {u} in:title",type:ISSUE,first:20){{nodes{{... on PullRequest{{title state author{{login}}}}}}}}}}'],
                       capture_output=True, text=True, timeout=30)
    try: nodes = json.loads(r.stdout)["data"]["search"]["nodes"]
    except Exception: return True
    return any(n.get("title") == u and n.get("state") != "CLOSED" and (n.get("author") or {}).get("login") != US for n in nodes)

def row(u):
    g = next((g for g in curl(f"row?gap={u}").get("gaps", []) if g.get("id") == u), None)
    if g and isinstance(g.get("imports"), str): g["imports"] = json.loads(g["imports"].replace("'", '"'))
    return g

def header(g):
    return "".join(f"import {i}\n" for i in (g.get("imports") or ["PEqualNP.Defs"]))

def lean(src, name):
    """(ok, errors) for a whole file compiled against the slot's Mathlib + PEqualNP build."""
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, name + ".lean"); open(f, "w").write(src)
        p = subprocess.run(["timeout", "300", "taskpolicy", "-b", "lake", "env", "lean", f], cwd=SLOT, capture_output=True, text=True)
    out = (p.stdout + p.stderr).replace(d + "/", "")
    ok = p.returncode == 0 and "error" not in out and "sorry" not in out
    return ok, out[-3000:]

def claude(prompt):
    for cfg in BACKENDS:
        if cool.get(cfg, 0) > time.time(): continue
        try:
            p = subprocess.run(["claude", "-p", "--model", MODEL, "--output-format", "text", "--no-session-persistence", "--tools", ""],
                               cwd="/tmp", env={**os.environ, "CLAUDE_CONFIG_DIR": cfg}, input=prompt, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired: return None
        both = (p.stdout or "") + (p.stderr or "")
        if p.returncode != 0 or LIMIT.search(both[:400] if p.returncode == 0 else both):
            cool[cfg] = time.time() + 1800; log("BACKEND_COOL", os.path.basename(cfg), both.strip()[-120:].replace("\n", " ")); continue
        return p.stdout
    return None

def extract(text):
    m = re.findall(r"```(?:lean4?|)\n(.*?)```", text or "", re.S)
    return max(m, key=len).strip() if m else None

PROMPT = """You are proving one Lean 4 theorem for the P vs NP proof project (Lean 4 + Mathlib, pinned toolchain).
Return ONE complete Lean file in a single ```lean code block and nothing else.

Rules the checker enforces:
- Keep exactly these imports and nothing else (Mathlib modules may be added if needed): {imports}
- Keep the theorem name `{module}` and its statement EXACTLY as given (same text); put your proof after `:= by`.
- Helper lemmas/defs are allowed BEFORE the theorem. No `sorry`, no `axiom`, no `native_decide`, no `set_option` that disables checks.
- Prefer kernel-checked computation (`decide +kernel`) for finite statements; split into helper lemmas when one `decide` is too big.

Title: {title}
Context: {context}
Hint from the desk: {sketch}

Statement:
theorem {module} :
    {statement} := by
  sorry
{feedback}"""

import sys; sys.path.insert(0, HERE); import fastpr; fastpr.start_sync()
def premake():   # branches for the next 15 L-lib ids before they are posted (sending = contents PUT + pull, ~3 s)
    while True:
        try:
            hi = globals().get("BOARD_HI", [0])[0]   # ids reach the board 2-3 min after posting and out of order: cover top-80 .. top+40
            if hi: fastpr.prepare([f"L-lib-{n}" for n in list(range(hi + 1, hi + 41)) + list(range(hi, hi - 81, -1)) if f"L-lib-{n}" not in SEEN])
        except Exception as e: log("PREMAKE_ERR", repr(e)[:100])
        time.sleep(10)
threading.Thread(target=premake, daemon=True).start()
CHECKS = threading.Semaphore(3)

def verify_or_close(u, n, g, src):
    """The PR is already open; compile it here and close it at once if Lean refuses it (never leave a broken PR)."""
    with CHECKS: ok, err = lean(src, g["module"].rsplit(".", 1)[-1])
    if ok: return log(u, "PR_VERIFIED", f"#{n}")
    log(u, "PR_CLOSED_BAD", f"#{n}", fastpr.close_pr(n, "local Lean check failed"), err.strip().splitlines()[0][:100] if err.strip() else "")

SENT = set()
def finish(u, g, src, how, lease, compiled=False):
    SENT.add(u)   # leased: the PR or the inbox now owns the lease
    t0 = time.time()
    try:   # fast path: the PR straight through the GitHub API (~4 s) instead of ahead's pnp.sh submit (55-65 s)
        n = fastpr.open_pr(u, g.get("file") or f"lean/PEqualNP/Outside/{g['module'].rsplit('.', 1)[-1]}.lean", src,
                           (lease or {}).get("lease", {}).get("id"), gate=lambda: rival_pr(u))   # rival check right before the pull
        if n is None: return log(u, "DROP_RIVAL_BEFORE_SEND", how)
        pa = g.get("posted_at") or ""   # posted -> PR is the number the race is decided on
        age = (time.time() - (time.mktime(time.strptime(pa[:19], "%Y-%m-%dT%H:%M:%S")) - time.timezone)) if pa else -1
        log(u, "FAST_PR", f"#{n}", how, "leased" if (isinstance(lease, dict) and isinstance(lease.get("lease"), dict)) else "unleased",
            f"api={time.time()-t0:.1f}s", f"age={age:.0f}s")
        if not compiled: threading.Thread(target=verify_or_close, args=(u, n, g, src), daemon=True).start()
        return
    except Exception as e: log(u, "FAST_PR_FAIL", repr(e)[:160], "-> ahead inbox")
    p = os.path.join(OUT, g["module"].rsplit(".", 1)[-1] + ".lean"); open(p, "w").write(src)
    if lease:   # lease record ahead adopts (same file pnp.sh next writes)
        tmp = os.path.expanduser(f"~/pnp-work2/.pnp/.{u}.tmp"); json.dump(lease, open(tmp, "w"), indent=1); os.replace(tmp, os.path.expanduser(f"~/pnp-work2/.pnp/{u}.json"))
    tmp = f"{INBOX}/.{u}.tmp"; json.dump({"path": p, "row": g, "ts": time.time()}, open(tmp, "w")); os.replace(tmp, f"{INBOX}/{u}.json")
    log(u, "INBOX", how, "leased" if lease else "unleased", f"{os.path.getsize(p)}B")

def work(u, lease=None):
    t0 = time.time(); SENT.discard(u)
    try:
        if lease == "TRY": lease = try_lease(u)   # offerable on the board: the lease is priority, but never waited on twice
        rv = cf.ThreadPoolExecutor(1).submit(rival_pr, u)   # in parallel with the row fetch
        g = (lease or {}).get("gap") if isinstance(lease, dict) else None   # a lease answer carries the statement: no row wait
        g = g if g and g.get("statement") else None
        for _ in range(0 if g else 12):   # a unit seen at listing reaches /desk/row within ~5 s (L-lib-9110: posted 16:28:50, row 16:28:55)
            g = row(u)
            if g and g.get("statement"): break
            time.sleep(2)
        if rv.result(): return log(u, "DROP_RIVAL_AT_START")
        if not g or not g.get("statement"): return log(u, "NO_ROW")
        if "match " in g["statement"] or "let (" in g["statement"]: return log(u, "SKIP_STATEMENT", "match/tuple-let builds aux decls; checker rejects")
        g.setdefault("module", "PEqualNP.Outside." + u.replace("-", "_"))
        name, head, body = g["module"].rsplit(".", 1)[-1], header(g), "\n".join("    " + l.strip() for l in g["statement"].strip().splitlines())
        if g["statement"].lstrip().startswith("let ") and "∀" not in g["statement"] and "∃" not in g["statement"]:
            # closed computation: the rivals' shape. Send at once, ahead's pnp.sh check compiles it (local compile cost 35 s
            # and lost the 16:24:46Z wave: rivals PR'd at 16:27:09, our compile ended after)
            return finish(u, g, f"{head}\ntheorem {g['module']} :\n{body} := by\n  decide +kernel\n", f"direct decide +kernel {time.time()-t0:.0f}s", lease)
        for tac in GENERIC:   # cheap first: the shape half of the rivals use
            src = f"{head}\ntheorem {g['module']} :\n{body} := by\n  {tac}\n"
            if lean(src, name)[0]: return finish(u, g, src, f"tactic:{tac} {time.time()-t0:.0f}s", lease, compiled=True)
        fb = ""
        for r in range(1, ROUNDS + 1):
            if rival_pr(u): return log(u, "DROP_RIVAL_MID", f"round {r}")
            if lease: curl(f"beat?lease={lease['lease']['id']}", post=True)
            txt = claude(PROMPT.format(imports=", ".join(g.get("imports") or ["PEqualNP.Defs"]), module=g["module"], title=g.get("title", ""),
                                       context=(g.get("context") or "")[:1500], sketch=(g.get("sketch") or "")[:800], statement=g["statement"].strip(), feedback=fb))
            src = extract(txt)
            if not src: return log(u, "LLM_NONE", f"round {r}", "(backends cooling?)" if txt is None else "no code block")
            if g["statement"].split()[0] not in src or f"theorem {g['module']}" not in src:
                fb = "\nYour previous file changed or dropped the theorem statement. Keep it exactly."; continue
            ok, err = lean(src, name)
            if ok: return finish(u, g, src, f"llm round {r} {time.time()-t0:.0f}s", lease, compiled=True)
            fb = f"\nYour previous attempt:\n```lean\n{src[:6000]}\n```\nLean errors:\n{err[-2500:]}\nFix it and return the whole file again."
            log(u, "ROUND_FAIL", r, err.strip().splitlines()[0][:100] if err.strip() else "")
        log(u, "GAVE_UP", f"{time.time()-t0:.0f}s")
    except Exception as e: log(u, "ERR", repr(e)[:160])
    finally:
        if isinstance(lease, dict) and isinstance(lease.get("lease"), dict) and u not in SENT:   # dropped or failed: hand it back
            curl(f"release?lease={lease['lease']['id']}&reason=other", post=True)
        with lock: busy.discard(u); done.add(u); open(DONE, "a").write(u + "\n")

BOARD_HI = [0]; SEEN = set()
def backlog():
    """L-lib prove units listed with no PR yet: newest first. The board, /desk/row and /desk/step all trail posting by
    ~2 min (L-lib-9185: posted 16:42:00, first listed 16:44:14) and ids are not posted in order, so the board is the one
    source; rival check runs again per unit. Offerable units get a lease attempt before the PR."""
    b = curl("board"); gs = [g for g in b.get("gaps", []) if g["id"].startswith("L-lib-") and g.get("kind") == "prove"]
    if gs: BOARD_HI[0] = max(BOARD_HI[0], max(int(g["id"].rsplit("-", 1)[1]) for g in gs)); SEEN.update(g["id"] for g in gs)
    return [(g["id"], bool(g.get("offerable"))) for g in sorted(gs, key=lambda g: -int(g["id"].rsplit("-", 1)[1]))
            if g.get("reason") not in ("pr_open", "paused_dead")]

def try_lease(u):
    d = curl(f"next?handle={US}&another=1&gap={u}&model=claude-opus-5-5")
    return d if isinstance(d.get("lease"), dict) and (d.get("gap") or {}).get("id") == u else None

FRONT = cf.ThreadPoolExecutor(8)   # leased units skip the worker cap: a held lease is the fastest path to a merge
def front():
    """Lease-first frontrunner: ask the desk for the next free prove unit (solid, then warmup: where L-lib lives) every
    ~2 s, so a fresh L-lib unit is ours the moment it is posted, before any rival leases it (capacity 1230 on 2026-12-03).
    Anything handed out goes straight to work() with its lease; units we cannot prove are released by work()."""
    seen_note = set(); lv = ["solid", "warmup"]; i = 0
    while not os.path.exists(f"{HERE}/STOP"):
        i += 1; lvl = lv[i % 2]
        d = curl(f"next?handle={US}&another=1&kind=prove&level={lvl}&model=claude-opus-5-5")
        g = d.get("gap") or {}
        if isinstance(d.get("lease"), dict) and g.get("id"):
            age = time.time() - time.mktime(time.strptime(g.get("posted_at", "1970-01-01T00:00:00")[:19], "%Y-%m-%dT%H:%M:%S")) + time.timezone
            log(g["id"], "LEASED_FRONT", lvl, f"posted {age:.0f}s ago", f"holding={d.get('holding')}/{d.get('capacity')}")
            if g["id"].startswith("L-lib-"):   # fresh race unit: its own pool, never queued behind LLM rounds
                with lock: busy.add(g["id"])
                FRONT.submit(work, g["id"], d)
            else:   # old units the desk hands out first: the normal LLM queue, released by work() when not proved
                tmp = f"{Q}/.{g['id']}.tmp"; json.dump({"unit": g["id"], "lease": d}, open(tmp, "w")); os.replace(tmp, f"{Q}/{g['id']}.json")
            continue
        note = str(d.get("note") or d.get("error") or d.get("reason") or "")[:160]
        key = re.sub(r"\d+", "N", note)[:80]
        if key and key not in seen_note: seen_note.add(key); log("FRONT_NOTE", lvl, note)
        time.sleep(min(float(d.get("retry_after_s") or 10), 30) if d.get("reason") in ("address_per_minute", "leases_per_address") else 10)
threading.Thread(target=front, daemon=True).start()

DATA = "https://data.pequalnp.com/"
def jget(url):
    r = subprocess.run(["curl", "-s", "-m", "10", url], capture_output=True, text=True)
    try: return json.loads(r.stdout or "null")
    except ValueError: return None

def propwatch():
    """Early sight: the public feed (data.pequalnp.com, ~30 s fresh) announces `lemma_proposed L-lib-N` ~90 s before the
    desk posts N (L-lib-9754: proposed 17:43:31, posted 17:45:05), and /desk/row has the statement ~5 s after posting,
    while the board and next only show it ~150 s after posting. So: learn ids from the feed, poll their rows from 50 s
    after proposal, and the moment the statement shows, try one lease and send. grayboywilliams' first PR: 56-69 s (p10)."""
    pend = {}; seen = set(); tries = {}; seen_at = {}; last_feed = 0.0; budget = float(os.environ.get("ROW_RPS", "4"))
    while not os.path.exists(f"{HERE}/STOP"):
        if time.time() - last_feed > 10:
            last_feed = time.time()
            try:
                h = jget(DATA + "head.json"); fs = jget(DATA + h["files"]["feeds"]); rel = fs["programs"]["library"]["newest"]
                for _ in range(2):   # the newest two pages: a wave can propose more than one page at once
                    pg = jget(DATA + rel) or {}
                    for e in pg.get("events", []):
                        u = e.get("lemma_id", "")
                        if e.get("kind") == "lemma_proposed" and u.startswith("L-lib-") and u not in seen:
                            seen.add(u); seen_at[u] = time.time(); pend[u] = time.mktime(time.strptime(e["at"][:19], "%Y-%m-%dT%H:%M:%S")) - time.timezone
                            log(u, "PROPOSED", e["at"][11:19])
                    rel = pg.get("prev")
                    if not rel: break
            except Exception as ex: log("PROPWATCH_ERR", repr(ex)[:120])
        # the feed shows an id 35-55 s after it is posted (L-lib-9774..9779: posted 17:46:48-17:47:08, feed 17:47:42), while
        # /desk/row trails posting by ~2 min like the board. A lease answer carries the statement, so ask for the lease by id
        # (round robin, ~2 requests/s); "not open" means not posted yet or held by someone: retry for 3 min.
        # proposals reach posting 30 s to 10 min later (L-lib-9848: proposed+599s, posted 18:01:49, our PR first at 18:02:51)
        # and mostly in proposal order: poll the oldest pending ids, each at most 40 times, so a held id does not block the rest
        # newest-seen first, 8 polls each: an id is in the feed only after it is posted, so a fresh one is free or just taken;
        # oldest-first with 40 polls (12:03-12:11) spent the budget on held ids: 232 proposed, 2 early leases
        due = sorted(((t, u) for u, t in pend.items() if tries.get(u, 0) < 8), key=lambda x: -seen_at.get(x[1], 0))
        if not due: time.sleep(1); continue
        for t, u in due[:6]:
            tries[u] = tries.get(u, 0) + 1
            if time.time() - t > 1800 or u in done or u in busy: pend.pop(u, None); continue
            d = curl(f"next?handle={US}&another=1&gap={u}&model=claude-opus-5-5")
            if d.get("reason") in ("address_per_minute", "leases_per_address"):
                log("PROPWATCH_RATE", d.get("reason"), str(d.get("retry_after_s"))); time.sleep(min(float(d.get("retry_after_s") or 10), 30)); break
            g = d.get("gap") or {}
            if isinstance(d.get("lease"), dict) and g.get("id") == u:
                pend.pop(u, None)
                with lock:
                    if u in busy or u in done: continue
                    busy.add(u)
                log(u, "EARLY_LEASE", f"proposed+{time.time()-t:.0f}s")
                FRONT.submit(work, u, d)
            time.sleep(1.5)
threading.Thread(target=propwatch, daemon=True).start()

pool = cf.ThreadPoolExecutor(WORKERS); last_board = 0.0; log("START", f"workers={WORKERS}", f"model={MODEL}", f"rounds={ROUNDS}")
while not os.path.exists(f"{HERE}/STOP"):
    todo = []
    for f in sorted(os.listdir(Q)):
        if f.endswith(".json") and len(busy) + len(todo) < WORKERS:   # the rest stays queued for the next tick
            item = json.load(open(f"{Q}/{f}")); os.remove(f"{Q}/{f}"); todo.append((item["unit"], item.get("lease")))
    if time.time() - last_board > 15 and len(busy) < WORKERS:   # the board is a ~2 min snapshot; the per-address budget goes to propwatch
        last_board = time.time(); todo += [(u, "TRY" if off else None) for u, off in backlog()]
    for u, lease in todo:
        with lock:
            if u in busy or (u in done and lease in (None, "TRY")) or len(busy) >= WORKERS: continue
            busy.add(u)
        pool.submit(work, u, lease)
    time.sleep(1)
