#!/usr/bin/env python3
"""fastpr.py: open one-file pull requests on pequalnp-proofs, batched.

2026-12-03 measurement: on the L-lib PRs that lost the race (1006 of 1813), the old path (ref + PUT contents + POST pulls,
3 REST writes per PR behind one lock, 80 writes/min secondary limit) took a median of 48 s and lost by a median of 24 s.
Now units that arrive together share ONE `git fast-import` and ONE `git push` (20 branches: 2.6 s + 5.7 s, 16.6 KiB,
measured 2026-12-04), so each PR costs a single REST write (POST pulls). Pulls open serially in (prio, arrival) order.
Base: the fork's main, fetched blobless (~1.3 s) and pinned on the fork as `fastpr-base`, so pushes are thin packs.
Author "Angel Damian" with the account's noreply address, so Shipping counts it as mini.

    python3 fastpr.py --selftest     pin the base, push 3 test branches in one batch, delete them; prints the timing
"""
import base64, heapq, http.client, itertools, json, os, queue, subprocess, sys, threading, time
UP, FORK, US, UID = "open-goat/pequalnp-proofs", "Caliko06/pequalnp-proofs", "Caliko06", 215410974
AUTHOR = {"name": "Angel Damian", "email": f"{UID}+{US}@users.noreply.github.com"}
TOKEN = subprocess.run(["gh", "auth", "token"], capture_output=True, text=True).stdout.strip()
HEADERS = {"Authorization": f"Bearer {TOKEN}", "Accept": "application/vnd.github+json",
           "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "pnp-fastpr", "Content-Type": "application/json"}
_tls = threading.local()

def _conn():
    c = getattr(_tls, "c", None)
    if c is None:
        c = http.client.HTTPSConnection("api.github.com", timeout=20)
        _tls.c = c
    return c

def _refresh_token():
    tok = subprocess.run(["gh", "auth", "token"], capture_output=True, text=True).stdout.strip()
    if tok: HEADERS["Authorization"] = f"Bearer {tok}"

def api(method, path, body=None):
    data = json.dumps(body).encode() if body is not None else None
    for attempt in range(2):
        try:
            c = _conn()
            c.request(method, "/" + path.lstrip("/"), body=data, headers=HEADERS)
            r = c.getresponse()
            raw = r.read()
            if r.status == 401 and attempt == 0:
                _refresh_token(); continue
            return r.status, (json.loads(raw) if raw else {})
        except Exception:
            try: _tls.c.close()
            except Exception: pass
            _tls.c = None
            if attempt == 1: raise

GITDIR = os.path.expanduser("~/pnp-work2/.pnp/fastpr.git"); URL = f"https://github.com/{FORK}.git"
BATCH_S = float(os.environ.get("FASTPR_BATCH_S", "0.15"))   # after the first job, wait this long for the rest of a burst
BASE_MAX_AGE = 600   # re-pin the base this often, only while idle (a PR on a 10-min-old base still adds one new file)
TIMING = {}          # unit -> "q= push=/batch pull=", for the caller's log line
_jobs = queue.Queue(); _pulls = []; _pull_cv = threading.Condition(); _seq = itertools.count()
_base = {"sha": "", "at": 0.0}; _last_pull = [0.0]; _block_until = [0.0]; _started = []; _start_lock = threading.Lock()

def _git(*a, input=None):
    tok = HEADERS["Authorization"].split(" ", 1)[1]
    env = {**os.environ, "GIT_DIR": GITDIR, "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "http.extraheader",
           "GIT_CONFIG_VALUE_0": "Authorization: Basic " + base64.b64encode(f"x-access-token:{tok}".encode()).decode()}
    p = subprocess.run(["git", *a], input=input, capture_output=True, env=env, timeout=120)
    if p.returncode: raise RuntimeError(f"git {a[0]} rc={p.returncode} {p.stderr.decode(errors='replace').strip()[-200:]}")
    return p.stdout.decode(errors="replace")

def pin_base():
    """Fast-forward the fork's main to upstream, fetch its trees without blobs and pin it on the fork as fastpr-base:
    the fork then advertises the base, so a batch push sends only the new blobs, trees and commits."""
    if not os.path.isdir(GITDIR): subprocess.run(["git", "init", "-q", "--bare", GITDIR], check=True)
    api("POST", f"repos/{FORK}/merge-upstream", {"branch": "main"})
    _git("fetch", "-q", "--depth=1", "--filter=blob:none", URL, "main")
    sha = _git("rev-parse", "FETCH_HEAD").strip()
    _git("push", "-q", "--force", URL, f"{sha}:refs/heads/fastpr-base")
    _base.update(sha=sha, at=time.time())

def import_push(items):
    """items: [(branch, path, content)]. One fast-import (each branch = base + one file) and one push for all of them."""
    if not _base["sha"]: pin_base()
    who = f"{AUTHOR['name']} <{AUTHOR['email']}> {int(time.time())} +0000"
    s = bytearray()
    for br, path, content in items:
        m, c = br.encode(), content.encode()
        s += f"commit refs/heads/{br}\nauthor {who}\ncommitter {who}\ndata {len(m)}\n".encode() + m
        s += f"\nfrom {_base['sha']}\nM 100644 inline {path}\ndata {len(c)}\n".encode() + c + b"\n"
    _git("fast-import", "--quiet", "--force", input=bytes(s))
    _git("push", "-q", "--force", URL, *[f"refs/heads/{br}" for br, _, _ in items])

def _safe(gate):   # a gate that raises counts as "rival": drop, never send blind
    try: return bool(gate())
    except Exception: return True

def _finish(j, n=None, err=None):
    j["n"] = n
    if err: j["err"] = err
    j["ev"].set()

def _push(batch):
    t0 = time.time(); stop = {}
    gates = [threading.Thread(target=lambda j=j: stop.__setitem__(id(j), _safe(j["gate"])), daemon=True) for j in batch if j["gate"]]
    for g in gates: g.start()   # the rival check runs while the branches are built and pushed
    try: import_push([(j["unit"], j["path"], j["content"]) for j in batch])
    except Exception as e:
        for j in batch: _finish(j, err=f"push {e!r}"[:200])
        return
    finally:
        for g in gates: g.join()
    for j in batch:
        if stop.get(id(j), False): _finish(j); continue
        j.update(pushed=time.time(), timing=f"q={t0-j['t']:.1f}s push={time.time()-t0:.1f}s/{len(batch)}")
        with _pull_cv: heapq.heappush(_pulls, (j["prio"], next(_seq), j)); _pull_cv.notify()

def _pusher():
    try: pin_base()   # at start, off the PR path (a first push that also pins took 20 s live, 12-05)
    except Exception: pass
    while True:
        try: j = _jobs.get(timeout=5)
        except queue.Empty:
            if time.time() - _base["at"] > BASE_MAX_AGE:
                try: pin_base()
                except Exception: pass
            continue
        time.sleep(BATCH_S); batch = [j]
        while True:
            try: batch.append(_jobs.get_nowait())
            except queue.Empty: break
        _push(batch)

_open1 = {"at": 0.0, "titles": {}}
def _rival_open_now(unit, allow=frozenset()):
    """Final check right before POST pulls, for every caller: the 100 newest open PRs, at most 2 s old.
    12-03: the caller's gate ran BEFORE a queue of up to 90 s, so rivals' PRs landed unseen (23 of our 198 open PRs are dups)."""
    try:
        if time.time() - _open1["at"] > 2:
            s, arr = api("GET", f"repos/{UP}/pulls?state=open&per_page=100")
            if s != 200 or not isinstance(arr, list): return True   # cannot see: do not send blind
            t = {}
            for x in arr:
                if (x.get("user") or {}).get("login") != US: t.setdefault(x["title"], set()).add(x["number"])
            _open1.update(at=time.time(), titles=t)
        return bool(_open1["titles"].get(unit, set()) - set(allow))   # allow: rival PRs Lean already rejected (hard units only)
    except Exception: return True

def _puller():
    while True:
        with _pull_cv:
            while not _pulls: _pull_cv.wait()
            _, _, j = heapq.heappop(_pulls)
        if j.get("dead"): continue
        time.sleep(max(0.0, _block_until[0] - time.time()))
        if (j["gate"] and time.time() - j["pushed"] > 10 and _safe(j["gate"])) or _rival_open_now(j["unit"], j["allow"]):
            _finish(j); continue   # never send onto a unit someone else already has an open PR for
        time.sleep(max(0.0, _last_pull[0] + 0.8 - time.time()))
        t0 = time.time()
        s, p = 0, "no answer"
        for _ in range(2):   # spacing counts from the request start: one write per 0.8 s stays under 80 writes/min
            _last_pull[0] = time.time()
            try: s, p = api("POST", f"repos/{UP}/pulls", {"title": j["unit"], "head": f"{US}:{j['unit']}", "base": "main",
                                                          "body": f"Lease: {j['lease']}\n" if j["lease"] else ""})
            except Exception as e: s, p = 0, repr(e)   # a dead puller thread would hang every caller
            if s not in (500, 502, 503): break
            time.sleep(0.5)
        if s == 201:
            TIMING[j["unit"]] = f"{j['timing']} pull={time.time()-t0:.1f}s"; _finish(j, p["number"])
        elif s == 403 and "secondary rate limit" in str(p).lower():
            _block_until[0] = time.time() + 60; j["cools"] = j.get("cools", 0) + 1
            if j["cools"] >= 3: _finish(j, err="pull 403 secondary rate limit (3 cooldowns)")
            else:
                with _pull_cv: heapq.heappush(_pulls, (j["prio"], next(_seq), j))
        else: _finish(j, err=f"pull {s} {str(p)[:200]}")

def start():
    with _start_lock:
        if _started: return
        _started.append(1)
        threading.Thread(target=_pusher, daemon=True).start(); threading.Thread(target=_puller, daemon=True).start()
start_sync = start   # old name, still called by llmprove

def open_pr(unit, path, content, lease_id=None, gate=None, prio=1, timeout=300, allow=frozenset()):
    """Queue a one-file PR and wait for it. Returns the PR number, or None when gate() (rival check, run during the push
    and again if the PR waited out a cooldown) says stop. Lower prio opens first: 0 for units a rival already leased."""
    start()
    j = {"unit": unit, "path": path, "content": content, "lease": lease_id, "gate": gate, "prio": prio, "t": time.time(), "ev": threading.Event(), "allow": allow}
    _jobs.put(j)
    if not j["ev"].wait(timeout):
        j["dead"] = True; raise RuntimeError(f"fastpr timeout {timeout}s")
    if j.get("err"): raise RuntimeError(j["err"])
    return j["n"]

def close_pr(n, why):
    api("POST", f"repos/{UP}/issues/{n}/comments", {"body": f"Closed by the sender: {why}"})
    return api("PATCH", f"repos/{UP}/pulls/{n}", {"state": "closed"})[0]

if __name__ == "__main__" and "--selftest" in sys.argv:
    t0 = time.time(); pin_base(); t1 = time.time()
    brs = [f"fastpr-selftest-{i}" for i in range(3)]
    import_push([(b, f"notes/{b}.txt", f"{b}\n") for b in brs]); t2 = time.time()
    _git("push", "-q", URL, *[f":refs/heads/{b}" for b in brs])
    print(f"pin {t1-t0:.2f}s  import+push(3) {t2-t1:.2f}s  base {_base['sha'][:10]}  test branches deleted")
