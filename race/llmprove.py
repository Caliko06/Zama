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
import concurrent.futures as cf, http.client, json, os, queue, re, subprocess, tempfile, threading, time
HERE = os.path.dirname(os.path.abspath(__file__))
Q = f"{HERE}/llm_q"; OUT = f"{HERE}/out/llmprove"; DONE = f"{HERE}/llmprove.done"
INBOX = os.path.expanduser("~/pnp-work2/.pnp/race/inbox"); SLOT = os.path.expanduser("~/pnp-slots/s3/lean")
DESK = "https://pequalnp.com/desk"; REPO = "open-goat/pequalnp-proofs"; US = "Caliko06"
ROUNDS = int(os.environ.get("LLM_ROUNDS", "4"))
BACKENDS = [os.path.expanduser(p.split(":", 1)[-1].strip()) for p in os.environ.get("LLM_BACKENDS", "").split(",") if p.strip()] or ["codex"]   # codex: 12-05 bench, L-lib-24475 Lean-verified in 23 s (rival 466 s)
CODEX_CWD = tempfile.mkdtemp(prefix="llm_codex_")   # empty dir: the agent CLI has nothing to read or edit
MODEL = os.environ.get("LLM_MODEL", "opus")
GENERIC = ["decide +kernel", "decide", "dsimp only; decide +kernel", "constructor <;> decide +kernel", "intros; decide +kernel", "simp", "norm_num", "omega", "rfl"]
LIMIT = re.compile(r"usage limit|rate limit|limit reached|quota|credit balance", re.I)
os.makedirs(Q, exist_ok=True); os.makedirs(OUT, exist_ok=True)
lock = threading.Lock(); busy = set(); cool = {}
done = set(open(DONE).read().split()) if os.path.exists(DONE) else set()

def log(*a):
    with lock: print(time.strftime("%T"), *a, flush=True)
_desk_tls = threading.local()
def _desk_conn():
    c = getattr(_desk_tls, "c", None)
    if c is None:
        c = http.client.HTTPSConnection("pequalnp.com", timeout=20)
        _desk_tls.c = c
    return c

def curl(path, post=False):
    """Persistent HTTP/1.1 keep-alive to pequalnp.com/desk (no curl fork+TLS per call; respects 429 retry_after_s)."""
    for attempt in range(2):
        try:
            c = _desk_conn()
            c.request("POST" if post else "GET", f"/desk/{path.lstrip('/')}", headers={"User-Agent": "curl/8.7.1", "Accept": "*/*"})
            r = c.getresponse(); raw = r.read()
            d = json.loads(raw) if raw else {}
            if r.status == 429 and attempt == 0:
                time.sleep(min(float(d.get("retry_after_s") or 2), 5))
                continue
            return d
        except Exception:
            try: _desk_tls.c.close()
            except Exception: pass
            _desk_tls.c = None
            if attempt == 1: return {}

_open_cache = {"at": 0.0, "rivals": set()}; _open_lock = threading.Lock()
def _refresh_open_rivals(max_age=5.0):
    """REST open-PR snapshot (5000 req/h vs GraphQL search's 30 req/min); avoids false DROP_RIVAL on search 403."""
    if time.time() - _open_cache["at"] < max_age:
        return True
    with _open_lock:
        if time.time() - _open_cache["at"] < max_age:
            return True
        rivals = set()
        ok = False
        for pg in (1, 2):
            s, arr = fastpr.api("GET", f"repos/{REPO}/pulls?state=open&per_page=100&page={pg}")
            if s != 200 or not isinstance(arr, list): break
            ok = True
            for pr in arr:
                if (pr.get("user") or {}).get("login") != US:
                    rivals.add(pr.get("title") or "")
            if len(arr) < 100: break
        if ok:
            _open_cache["rivals"] = rivals
            _open_cache["at"] = time.time()
        return ok

def rival_pr(u):
    """True when anyone else has a PR for u (open or merged). Checks REST open-PR cache first (0 GraphQL search quota)."""
    rest_ok = _refresh_open_rivals()
    if rest_ok and u in _open_cache["rivals"]:
        return True
    try:
        s, d = fastpr.api("POST", "graphql", {"query": f'{{search(query:"repo:{REPO} is:pr {u} in:title",type:ISSUE,first:20){{nodes{{... on PullRequest{{title state author{{login}}}}}}}}}}'})
        if s != 200:
            # If GraphQL search hits its 30/min limit but REST open-PR cache is fresh (<10s), trust REST instead of dropping every unit.
            return False if (rest_ok and time.time() - _open_cache["at"] < 10.0) else True
        nodes = d["data"]["search"]["nodes"]
    except Exception:
        return False if (rest_ok and time.time() - _open_cache["at"] < 10.0) else True
    return any(n.get("title") == u and n.get("state") != "CLOSED" and (n.get("author") or {}).get("login") != US for n in nodes)

def rival_prs(u):
    """Others' PRs on u as [(number, state)], via GraphQL search; None when the search fails."""
    try:
        s, d = fastpr.api("POST", "graphql", {"query": f'{{search(query:"repo:{REPO} is:pr {u} in:title",type:ISSUE,first:20){{nodes{{... on PullRequest{{number title state author{{login}}}}}}}}}}'})
        if s != 200: return None
        return [(n["number"], n["state"]) for n in d["data"]["search"]["nodes"] if n.get("title") == u and (n.get("author") or {}).get("login") != US]
    except Exception: return None

INVALID = {}   # rival PR number -> True when Lean rejects its file
def rival_invalid(n, max_lines=200):
    """True only when the rival's single file is small (<= 200 lines: the check must cost less than the unit) and Lean
    rejects it with a real error (not a timeout or memory cap). 12-05: 70 of 87 hard ∀ rival files were `decide +kernel` on unbounded ∀."""
    if n in INVALID: return INVALID[n]
    s, fs = fastpr.api("GET", f"repos/{REPO}/pulls/{n}/files")
    lines = [l[1:] for l in ((fs[0].get("patch") or "") if s == 200 and isinstance(fs, list) and len(fs) == 1 else "").splitlines() if l.startswith("+")]
    if not lines or len(lines) > max_lines: return False   # too big to check for what the unit is worth: treat as valid
    res = lean_air("\n".join(lines) + "\n", f"rv{n}")
    INVALID[n] = bool(res) and not res[0] and "error" in res[1] and not re.search(r"memory|timeout|deterministic", res[1], re.I)
    return INVALID[n]

def hard_exception(u, g):
    """OWNER 2026-12-05 ("solo en las hard o las que no nos cueste más el caldo que las albóndigas"): a rival PR that provably
    fails Lean does not stop us. Hard units: rival files up to 1000 lines are checked; any other unit only when the rival file is
    cheap to check (<= 200 lines). Returns those rival PR numbers, or None (= drop) when a rival PR is merged or may be valid."""
    cap = 1000 if g.get("level") == "hard" else 200
    prs = rival_prs(u)
    if not prs or any(st == "MERGED" for _, st in prs): return None
    opn = [n for n, st in prs if st == "OPEN"]
    return frozenset(opn) if opn and all(rival_invalid(n, cap) for n in opn) else None

def rival_beyond(u, known):
    """The gate: with no known-invalid rivals it is rival_pr; otherwise any rival PR outside `known` (or merged) stops us."""
    if not known: return rival_pr(u)
    prs = rival_prs(u)
    return prs is None or any(st == "MERGED" or (st == "OPEN" and n not in known) for n, st in prs)

def row(u):
    g = next((g for g in curl(f"row?gap={u}").get("gaps", []) if g.get("id") == u), None)
    if g and isinstance(g.get("imports"), str): g["imports"] = json.loads(g["imports"].replace("'", '"'))
    return g

def header(g):
    return "".join(f"import {i}\n" for i in (g.get("imports") or ["PEqualNP.Defs"]))

AIRH = os.environ.get("PNP_AIR_HOST", "air")  # ssh host or ~/.ssh/config alias of the second Mac
AIRK = ["-o", "BatchMode=yes", "-o", "ConnectTimeout=8", "-o", "ControlMaster=auto",
        "-o", "ControlPath=/tmp/pnp_air_mux_%C", "-o", "ControlPersist=600", "-i", os.path.expanduser("~/.ssh/id_air")]
AIR_SLOTS = threading.Semaphore(int(os.environ.get("LLM_AIR_SLOTS", "6")))
LEAN_MEM_MB = int(os.environ.get("LLM_LEAN_MEM_MB", "6000"))   # 4500 fails "excessive memory consumption" on files that import Mathlib (12-05, Air)
_env_lock = threading.Lock(); _air_env = {"at": 0.0, "bin": "", "path": ""}; _mini_env = {"at": 0.0, "bin": "", "path": ""}

def _get_air_env():
    """Cache Air's lean binary + LEAN_PATH from ONE canonical clone (~/pnp-cal/lean) so all workers share .olean inodes and skip 689 MB lake."""
    if _air_env["bin"] and time.time() - _air_env["at"] < 1800:
        return _air_env["bin"], _air_env["path"]
    with _env_lock:
        if _air_env["bin"] and time.time() - _air_env["at"] < 1800:
            return _air_env["bin"], _air_env["path"]
        cmd = 'cd ~/pnp-cal/lean && PATH="$HOME/.elan/bin:$PATH" sh -c \'echo "$(lake env which lean)"; lake env printenv LEAN_PATH\''
        p = subprocess.run(["ssh", *AIRK, AIRH, cmd], capture_output=True, text=True, timeout=30)
        lines = [l.strip() for l in p.stdout.splitlines() if l.strip()]
        if p.returncode == 0 and len(lines) >= 2:
            _air_env.update(at=time.time(), bin=lines[0], path=lines[1])
            return lines[0], lines[1]
    return "", ""

def _get_mini_env():
    if _mini_env["bin"] and time.time() - _mini_env["at"] < 1800:
        return _mini_env["bin"], _mini_env["path"]
    with _env_lock:
        if _mini_env["bin"] and time.time() - _mini_env["at"] < 1800:
            return _mini_env["bin"], _mini_env["path"]
        lb = subprocess.run(["lake", "env", "which", "lean"], cwd=SLOT, capture_output=True, text=True, timeout=30).stdout.strip()
        lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=SLOT, capture_output=True, text=True, timeout=30).stdout.strip()
        if lb and lp:
            _mini_env.update(at=time.time(), bin=lb, path=lp)
            return lb, lp
    return "", ""

def lean_air(src, name):
    """Verify on Air via direct `lean -j 1 -M` (no 689 MB `lake` wrapper, shared .olean inodes in ~/pnp-cal/lean). Returns (ok, err, where) or None on SSH error."""
    with AIR_SLOTS:
        try:
            lb, lp = _get_air_env()
            if not lb: return None
            cmd = (f'f=$(mktemp /tmp/lv_{name}_XXXXXX.lean); cat > "$f"; '
                   f'LEAN_PATH={lp!r} {lb!r} -j 1 -M {LEAN_MEM_MB} "$f"; rc=$?; rm -f "$f"; exit $rc')
            p = subprocess.run(["ssh", *AIRK, AIRH, cmd], input=src, capture_output=True, text=True, timeout=300)
            if p.returncode == 255: return None   # SSH transport failure -> fall back to Mini
            out = p.stdout + p.stderr
            ok = p.returncode == 0 and "error" not in out and "sorry" not in out
            return ok, out[-3000:], "air:direct"
        except Exception:
            return None

def lean(src, name):
    """(ok, errors) via direct `lean -j 1 -M` against Mini's shared .olean tree (fallback to `lake env lean` if env probe fails)."""
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, name + ".lean"); open(f, "w").write(src)
        lb, lp = _get_mini_env()
        if lb and lp:
            p = subprocess.run(["timeout", "300", lb, "-j", "1", "-M", str(LEAN_MEM_MB), f],
                               cwd=SLOT, env={**os.environ, "LEAN_PATH": lp}, capture_output=True, text=True)
        else:
            p = subprocess.run(["timeout", "300", "lake", "env", "lean", "-j", "1", "-M", str(LEAN_MEM_MB), f],
                               cwd=SLOT, capture_output=True, text=True)
    out = (p.stdout + p.stderr).replace(d + "/", "")
    ok = p.returncode == 0 and "error" not in out and "sorry" not in out
    return ok, out[-3000:]

CODEX_SLOTS = threading.Semaphore(4)
def codex(prompt):
    with CODEX_SLOTS, tempfile.NamedTemporaryFile("r", suffix=".txt") as f:
        p = subprocess.run(["codex", "exec", "--skip-git-repo-check", "--ephemeral", "-s", "read-only", "-C", CODEX_CWD,
                            "--output-last-message", f.name, "-"], input=prompt, capture_output=True, text=True, timeout=300, cwd=CODEX_CWD)
        return open(f.name).read() or None, p

def claude(prompt):
    for cfg in BACKENDS:
        if cool.get(cfg, 0) > time.time(): continue
        if cfg == "codex":
            try: txt, p = codex(prompt)
            except subprocess.TimeoutExpired: return None
            if txt: return txt
            cool[cfg] = time.time() + 300; log("BACKEND_COOL", "codex", ((p.stdout or "") + (p.stderr or "")).strip()[-120:].replace("\n", " ")); continue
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
CLUSTERS = set()   # tracked for diagnostics; speculative premake disabled so 100% of GitHub's 500/h content-creation quota goes to real PRs
CHECKS = threading.Semaphore(3)

_waves_cache = {"at": 0.0, "items": []}
def match_blueprint(title):
    """Find a rival wave template in pipeline/waves.json matching this unit's title (zero-shot blueprint for new waves)."""
    if not title: return None
    if time.time() - _waves_cache["at"] > 30:
        try:
            _waves_cache["items"] = [w for w in json.load(open(f"{HERE}/waves.json")).get("uncovered", []) if w.get("template") and os.path.exists(w["template"])]
            _waves_cache["at"] = time.time()
        except Exception: pass
    tn = re.sub(r"\b\d+\b", "N", title)
    for w in _waves_cache["items"]:
        wt = w.get("title") or ""
        prefix = wt.split("<LIST>")[0].strip()
        if prefix and tn.startswith(prefix):
            return w["hash"], w["template"]
    return None

def transplant_src(g, tpl_path):
    """Transplant a rival's proof body onto g's statement + imports (in-memory sol/transplant.py)."""
    src = open(tpl_path, errors="replace").read()
    m = re.search(r"theorem\s+PEqualNP\.Outside\.(\w+)\s*:", src)
    if not m: return None
    theirs, ours = m.group(1), g["module"].rsplit(".", 1)[-1]
    i, lets, assigns, pf0 = m.end(), 0, 0, None
    for t in re.finditer(r"\blet\b|\bhave\b|:=", src[i:]):
        if t.group() == ":=":
            if assigns == lets: pf0 = i + t.end(); break
            assigns += 1
        else: lets += 1
    if pf0 is None: return None
    ts = m.start()
    imports = []
    for l in src[:ts].splitlines() + [f"import {x}" for x in (g.get("imports") or ["PEqualNP.Defs"])]:
        if l.startswith("import ") and l not in imports: imports.append(l)
    head = [l for l in src[:ts].splitlines() if not l.startswith("import ")]
    body = "\n".join(head) + f"\ntheorem PEqualNP.Outside.{theirs} :\n  {g['statement'].strip()}\n  :={src[pf0:]}"
    return "\n".join(imports) + "\n" + body.replace(theirs, ours).lstrip("\n")

def lean_any(src, name):
    """Prefer Air's 6 idle clones; fall back to Mini under CHECKS semaphore (never OOM Mini with 24 concurrent leans)."""
    res = lean_air(src, name)
    if res is not None: return res[0], res[1], res[2]
    with CHECKS: ok, err = lean(src, name)
    return ok, err, "mini"

def verify_or_close(u, n, g, src):
    """The PR is already open; verify on Air's 6 idle clones (fallback Mini), close at once if Lean refuses it."""
    ok, err, where = lean_any(src, g["module"].rsplit(".", 1)[-1])
    if ok: return log(u, "PR_VERIFIED", f"#{n}", where)
    log(u, "PR_CLOSED_BAD", f"#{n}", where, fastpr.close_pr(n, "local Lean check failed"), err.strip().splitlines()[0][:100] if err.strip() else "")

SENT = set(); RETRYABLE = set(); RIVAL_HELD = set()   # RIVAL_HELD: a rival leased it, so its PR opens first
def finish(u, g, src, how, lease, compiled=False, known=frozenset()):
    SENT.add(u)   # leased: the PR or the inbox now owns the lease
    t0 = time.time()
    try:   # fast path: the PR straight through the GitHub API (~4 s) instead of ahead's pnp.sh submit (55-65 s)
        n = fastpr.open_pr(u, g.get("file") or f"lean/PEqualNP/Outside/{g['module'].rsplit('.', 1)[-1]}.lean", src,
                           (lease or {}).get("lease", {}).get("id"), gate=lambda: rival_beyond(u, known), prio=0 if u in RIVAL_HELD else 1, allow=known)
        if n is None: return log(u, "DROP_RIVAL_BEFORE_SEND", how)
        pa = g.get("posted_at") or ""   # posted -> PR is the number the race is decided on
        age = (time.time() - (time.mktime(time.strptime(pa[:19], "%Y-%m-%dT%H:%M:%S")) - time.timezone)) if pa else -1
        log(u, "FAST_PR", f"#{n}", how, "leased" if (isinstance(lease, dict) and isinstance(lease.get("lease"), dict)) else "unleased",
            f"api={time.time()-t0:.1f}s", f"age={age:.0f}s", fastpr.TIMING.pop(u, ""))
        if not compiled: threading.Thread(target=verify_or_close, args=(u, n, g, src), daemon=True).start()
        return
    except Exception as e:
        if "secondary rate" in repr(e).lower():
            RETRYABLE.add(u); SENT.discard(u)
            return log(u, "FAST_PR_COOL", repr(e)[:120])   # never dump to ahead inbox: gh pr create hits the same GitHub 403 and extends the block
        log(u, "FAST_PR_FAIL", repr(e)[:160], "-> ahead inbox")
    p = os.path.join(OUT, g["module"].rsplit(".", 1)[-1] + ".lean"); open(p, "w").write(src)
    if lease:   # lease record ahead adopts (same file pnp.sh next writes)
        tmp = os.path.expanduser(f"~/pnp-work2/.pnp/.{u}.tmp"); json.dump(lease, open(tmp, "w"), indent=1); os.replace(tmp, os.path.expanduser(f"~/pnp-work2/.pnp/{u}.json"))
    tmp = f"{INBOX}/.{u}.tmp"; json.dump({"path": p, "row": g, "ts": time.time()}, open(tmp, "w")); os.replace(tmp, f"{INBOX}/{u}.json")
    log(u, "INBOX", how, "leased" if lease else "unleased", f"{os.path.getsize(p)}B")

def work(u, lease=None):
    t0 = time.time(); SENT.discard(u); RETRYABLE.discard(u)
    try:
        g = (lease or {}).get("gap") if isinstance(lease, dict) else None   # a lease answer carries the statement: no row wait
        g = g if g and g.get("statement") else None
        for _ in range(0 if g else 3):
            g = row(u)
            if g and g.get("statement"): break
            time.sleep(1.5)
        if not g or not g.get("statement"): RETRYABLE.add(u); return log(u, "NO_ROW")
        if "match " in g["statement"] or "let (" in g["statement"]: return log(u, "SKIP_STATEMENT", "match/tuple-let builds aux decls; checker rejects")
        g.setdefault("module", "PEqualNP.Outside." + u.replace("-", "_"))
        name, head, body = g["module"].rsplit(".", 1)[-1], header(g), "\n".join("    " + l.strip() for l in g["statement"].strip().splitlines())
        if g["statement"].lstrip().startswith("let ") and "∀" not in g["statement"] and "∃" not in g["statement"]:
            # Fast path: skip redundant start rival_pr (open_pr runs rival_pr in parallel with put_file right before POST pulls).
            return finish(u, g, f"{head}\ntheorem {g['module']} :\n{body} := by\n  decide +kernel\n", f"direct decide +kernel {time.time()-t0:.0f}s", lease)
        known = frozenset()
        if rival_pr(u):
            known = hard_exception(u, g)
            if not known: return log(u, "DROP_RIVAL_AT_START")
            log(u, "RIVAL_INVALID", g.get("level"), "rival PRs fail Lean:", ",".join(f"#{n}" for n in sorted(known)))
        bp = match_blueprint(g.get("title", ""))
        if bp:   # zero-shot blueprint transplant from rival's first PR on this wave
            tsrc = transplant_src(g, bp[1])
            if tsrc and lean_any(tsrc, name)[0]:
                return finish(u, g, tsrc, f"blueprint:{bp[0]} {time.time()-t0:.0f}s", lease, compiled=True, known=known)
        for tac in GENERIC:   # cheap first: the shape half of the rivals use
            src = f"{head}\ntheorem {g['module']} :\n{body} := by\n  {tac}\n"
            if lean_any(src, name)[0]: return finish(u, g, src, f"tactic:{tac} {time.time()-t0:.0f}s", lease, compiled=True, known=known)
        if all(cool.get(cfg, 0) > time.time() for cfg in BACKENDS):
            return log(u, "SKIP_NO_LLM", f"{time.time()-t0:.0f}s")
        fb = ""
        for r in range(1, ROUNDS + 1):
            if rival_beyond(u, known): return log(u, "DROP_RIVAL_MID", f"round {r}")
            if lease: curl(f"beat?lease={lease['lease']['id']}", post=True)
            txt = claude(PROMPT.format(imports=", ".join(g.get("imports") or ["PEqualNP.Defs"]), module=g["module"], title=g.get("title", ""),
                                       context=(g.get("context") or "")[:1500], sketch=(g.get("sketch") or "")[:800], statement=g["statement"].strip(), feedback=fb))
            src = extract(txt)
            if not src: return log(u, "LLM_NONE", f"round {r}", "(backends cooling?)" if txt is None else "no code block")
            if g["statement"].split()[0] not in src or f"theorem {g['module']}" not in src:
                fb = "\nYour previous file changed or dropped the theorem statement. Keep it exactly."; continue
            ok, err, _ = lean_any(src, name)
            if ok: return finish(u, g, src, f"llm round {r} {time.time()-t0:.0f}s", lease, compiled=True, known=known)
            fb = f"\nYour previous attempt:\n```lean\n{src[:6000]}\n```\nLean errors:\n{err[-2500:]}\nFix it and return the whole file again."
            log(u, "ROUND_FAIL", r, err.strip().splitlines()[0][:100] if err.strip() else "")
        log(u, "GAVE_UP", f"{time.time()-t0:.0f}s")
    except Exception as e: log(u, "ERR", repr(e)[:160])
    finally:
        if isinstance(lease, dict) and isinstance(lease.get("lease"), dict) and u not in SENT:   # dropped or failed: hand it back
            curl(f"release?lease={lease['lease']['id']}&reason=other", post=True)
        with lock:
            busy.discard(u)
            if u not in RETRYABLE:
                done.add(u); open(DONE, "a").write(u + "\n")

BOARD_HI = [0]; SEEN = set(); BOARD_IDS = set()
def backlog():
    """L-lib prove units listed with no PR yet: newest first. The board, /desk/row and /desk/step all trail posting by
    ~2 min (L-lib-9185: posted 16:42:00, first listed 16:44:14) and ids are not posted in order, so the board is the one
    source; rival check runs again per unit. Offerable units get a lease attempt before the PR."""
    b = curl("board"); gs = [g for g in b.get("gaps", []) if g["id"].startswith("L-lib-") and g.get("kind") == "prove"]
    if b.get("gaps"): BOARD_IDS.clear(); BOARD_IDS.update(g["id"] for g in b["gaps"])
    if gs:
        ids = sorted(int(g["id"].rsplit("-", 1)[1]) for g in gs)
        BOARD_HI[0] = max(BOARD_HI[0], ids[-1]); SEEN.update(g["id"] for g in gs)
        cls = []
        for i in ids:
            if not cls or i - cls[-1] > 40: cls.append(i)
            else: cls[-1] = i
        CLUSTERS.update(cls)
    return [(g["id"], bool(g.get("offerable"))) for g in sorted(gs, key=lambda g: -int(g["id"].rsplit("-", 1)[1]))
            if g.get("reason") not in ("pr_open", "paused_dead")]

def try_lease(u):
    d = curl(f"next?handle={US}&another=1&gap={u}&model=claude-opus-5-5")
    return d if isinstance(d.get("lease"), dict) and (d.get("gap") or {}).get("id") == u else None

FRONT = cf.ThreadPoolExecutor(24)   # fast L-lib lane: leased warmup + real-time /desk/leases snipes + board bursts
def front():
    """Pure warmup lease-first frontrunner: L-lib waves drop in batches at level=warmup. Poll warmup every 2 s (no sleep on
    hit, so a whole batch is grabbed at once). Never enqueue non-L-lib units (which burned 8 GB RAM on dead Claude backends):
    release any non-L-lib lease immediately."""
    seen_note = set(); levels = ["warmup", "hard"]   # hard = the ∀ L-lib steps codex proves (12-05: the desk pointed at them)
    while not os.path.exists(f"{HERE}/STOP"):
        if os.path.exists(f"{HERE}/SLEEPING"):
            time.sleep(15); continue
        levels.reverse(); level = levels[0]
        d = curl(f"next?handle={US}&another=1&kind=prove&level={level}&model=claude-opus-5-5")
        g = d.get("gap") or {}
        if isinstance(d.get("lease"), dict) and g.get("id"):
            u = g["id"]
            if u.startswith("L-lib-"):
                pa = g.get("posted_at") or "1970-01-01T00:00:00"
                age = time.time() - (time.mktime(time.strptime(pa[:19], "%Y-%m-%dT%H:%M:%S")) - time.timezone)
                log(u, "LEASED_FRONT", level, f"posted {age:.0f}s ago", f"holding={d.get('holding')}/{d.get('capacity')}")
                with lock:
                    if u in busy or u in done: continue
                    busy.add(u)
                FRONT.submit(work, u, d)
            else:
                curl(f"release?lease={d['lease']['id']}&reason=other", post=True)
            continue
        note = str(d.get("note") or d.get("error") or d.get("reason") or "")[:160]
        key = re.sub(r"\d+", "N", note)[:80]
        if key and key not in seen_note: seen_note.add(key); log("FRONT_NOTE", level, note)
        time.sleep(min(float(d.get("retry_after_s") or 3), 30) if d.get("reason") in ("address_per_minute", "leases_per_address") else 3)
threading.Thread(target=front, daemon=True).start()

def leasewatch():
    """Real-time /desk/leases sniper (replaces propwatch): /desk/leases lists every rival's L-lib lease the millisecond
    it is taken (0 lag vs ~150 s board lag) and /desk/row already has the statement. Since rivals compile locally for
    15-90 s before opening a PR and first PR wins (354/357), sniping unleased via fastpr beats them by 30-80 s."""
    seen_ls = set()
    while not os.path.exists(f"{HERE}/STOP"):
        if os.path.exists(f"{HERE}/SLEEPING"):
            time.sleep(15); continue
        try:
            ls = curl("leases")
            if ls.get("reason") == "address_per_minute":
                time.sleep(min(float(ls.get("retry_after_s") or 5), 15)); continue
            now = time.time()
            live = [x for x in ls.get("live", []) if (x.get("gap") or "").startswith("L-lib-")]
            if live:
                ids = sorted(int(x["gap"].rsplit("-", 1)[1]) for x in live)
                BOARD_HI[0] = max(BOARD_HI[0], ids[-1])
                cls = []
                for i in ids:
                    if not cls or i - cls[-1] > 40: cls.append(i)
                    else: cls[-1] = i
                CLUSTERS.clear(); CLUSTERS.update(cls)
            for x in sorted(live, key=lambda x: x.get("since", ""), reverse=True):
                u = x["gap"]
                if u in seen_ls or x.get("handle") == US: continue
                since = x.get("since") or ""
                if not since: continue
                age_s = now - (time.mktime(time.strptime(since[:19], "%Y-%m-%dT%H:%M:%S")) - time.timezone)
                seen_ls.add(u)
                if age_s > 180: continue   # only fresh leases where rival hasn't opened PR yet
                with lock:
                    if u in busy or u in done: continue
                    busy.add(u)
                RIVAL_HELD.add(u); log(u, "LEASE_SNIPE", x.get("handle", "?"), f"since+{age_s:.0f}s")
                FRONT.submit(work, u, None)
        except Exception as ex:
            log("LEASEWATCH_ERR", repr(ex)[:120])
        time.sleep(2)
threading.Thread(target=leasewatch, daemon=True).start()

def hardsweep():
    """Feeds work() with L-lib units that already have an open rival PR; work() keeps only HARD ones whose rivals fail Lean."""
    seen = set()
    try: todo = [x["id"] for x in json.load(open(os.path.expanduser(os.environ.get("LLM_CORPUS", "~/pequalnp-auto/workstreams/lib_forall/corpus.json"))))]
    except Exception: todo = []
    while not os.path.exists(f"{HERE}/STOP"):
        if os.path.exists(f"{HERE}/SLEEPING"): time.sleep(15); continue
        if not todo:
            s, arr = fastpr.api("GET", f"repos/{REPO}/pulls?state=open&per_page=100")
            todo = [x["title"] for x in (arr if s == 200 and isinstance(arr, list) else []) if (x.get("title") or "").startswith("L-lib-")
                    and (x.get("user") or {}).get("login") != US and x["title"] not in seen]
            if not todo: time.sleep(30); continue
        u = todo.pop(0)
        if u in seen: continue
        seen.add(u)
        with lock:
            if u in busy or u in done: continue
            busy.add(u)
        FRONT.submit(work, u, None); time.sleep(5)
threading.Thread(target=hardsweep, daemon=True).start()

last_board = 0.0; log("START", f"workers=24", f"air=6", f"model={MODEL}", f"rounds={ROUNDS}")
while not os.path.exists(f"{HERE}/STOP"):
    if os.path.exists(f"{HERE}/SLEEPING"):
        time.sleep(15); continue
    if time.time() - last_board > 12:   # board fallback without burning /desk/next budget (unleased wins 354/357)
        last_board = time.time()
        for u, off in backlog():
            with lock:
                if u in busy or u in done: continue
                busy.add(u)
            FRONT.submit(work, u, None)
    time.sleep(1)
