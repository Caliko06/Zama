#!/usr/bin/env python3
"""fastpr.py: open a one-file pull request through the GitHub API in ~2 s (no clone, no fetch, no push).

`pnp.sh submit` spends 25-35 s per unit (desk round trips, git commit, `git fetch` of upstream main, push, gh pr create);
in the L-lib race the median gap between the first and second PR is 7 s (2026-12-03, 201 units). join.txt allows sending
without pnp.sh: one branch, one commit, one file, title = unit id, body `Lease: <id>` when leased.
Calls: tree (inline content, base = upstream main tree) -> commit (parent = upstream main) -> ref on the fork -> pull.
The author is "Angel Damian" with the account's noreply address, so Shipping counts it as mini.

    python3 fastpr.py --selftest     tree + commit + ref on the fork, then delete the ref; prints the timing
"""
import base64, json, os, subprocess, sys, threading, time, urllib.request, urllib.error
UP, FORK, US, UID = "open-goat/pequalnp-proofs", "Caliko06/pequalnp-proofs", "Caliko06", 215410974
AUTHOR = {"name": "Angel Damian", "email": f"{UID}+{US}@users.noreply.github.com"}
TOKEN = subprocess.run(["gh", "auth", "token"], capture_output=True, text=True).stdout.strip()
_main = {"at": 0.0, "sha": "", "tree": ""}; _lock = threading.Lock()

def api(method, path, body=None):
    req = urllib.request.Request("https://api.github.com/" + path, method=method, data=json.dumps(body).encode() if body is not None else None,
                                 headers={"Authorization": f"Bearer {TOKEN}", "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            t = r.read(); return r.status, (json.loads(t) if t else {})
    except urllib.error.HTTPError as e:
        try: return e.code, json.loads(e.read() or b"{}")
        except ValueError: return e.code, {}

def sync():
    """Fast-forward the fork's main to upstream (the fork must hold the objects the new tree/commit point at)."""
    api("POST", f"repos/{FORK}/merge-upstream", {"branch": "main"})
    s, r = api("GET", f"repos/{FORK}/commits/main")
    if s == 200:
        with _lock: _main.update(at=time.time(), sha=r["sha"], tree=r["commit"]["tree"]["sha"])

def start_sync(every=15):   # keep the base fresh off the PR path
    def loop():
        while True:
            try: sync()
            except Exception: pass
            time.sleep(every)
    threading.Thread(target=loop, daemon=True).start()

def main_head(max_age=60):
    if time.time() - _main["at"] > max_age: sync()
    return _main["sha"], _main["tree"]

def branch_commit(branch, path, content, message):
    sha, tree = main_head()
    s, t = api("POST", f"repos/{FORK}/git/trees", {"base_tree": tree, "tree": [{"path": path, "mode": "100644", "type": "blob", "content": content}]})
    if s != 201: raise RuntimeError(f"tree {s} {str(t)[:160]}")
    s, c = api("POST", f"repos/{FORK}/git/commits", {"message": message, "tree": t["sha"], "parents": [sha], "author": AUTHOR})
    if s != 201: raise RuntimeError(f"commit {s} {str(c)[:160]}")
    s, r = api("POST", f"repos/{FORK}/git/refs", {"ref": f"refs/heads/{branch}", "sha": c["sha"]})
    if s == 422: s, r = api("PATCH", f"repos/{FORK}/git/refs/heads/{branch}", {"sha": c["sha"], "force": True})
    if s not in (200, 201): raise RuntimeError(f"ref {s} {str(r)[:160]}")
    return c["sha"]

READY = set(); _gate = {}   # branches already pointing at a recent main (made before their unit is posted: ids are sequential)

def prepare(units, pace=0.8):
    """Create branch <unit> = fork main for ids not on the board yet, so sending is 2 calls (contents PUT + pull).
    pace keeps ref creation under GitHub's 80 writes/minute."""
    sha, _ = main_head()
    for u in units:
        if u in READY: continue
        time.sleep(pace)
        s, _ = api("POST", f"repos/{FORK}/git/refs", {"ref": f"refs/heads/{u}", "sha": sha})
        if s in (201, 422): READY.add(u)   # 422: exists already (fine: contents PUT commits on top of it)

def put_file(branch, path, content):
    body = {"message": branch, "content": base64.b64encode(content.encode()).decode(), "branch": branch, "author": AUTHOR, "committer": AUTHOR}
    s, r = api("PUT", f"repos/{FORK}/contents/{path}", body)
    if s == 422:   # the branch already holds this path (an earlier try): update it in place
        s2, cur = api("GET", f"repos/{FORK}/contents/{path}?ref={branch}")
        if s2 == 200: s, r = api("PUT", f"repos/{FORK}/contents/{path}", {**body, "sha": cur["sha"]})
    if s not in (200, 201): raise RuntimeError(f"contents {s} {str(r)[:160]}")

def open_pr(unit, path, content, lease_id=None, gate=None):
    """Returns the PR number (None when gate() says stop). Branch = fork main (premade when possible), the file
    through the contents API (no tree call: base_tree on this repo timed out, 4 of 9 sends at 16:44Z), then the pull.
    gate: called right before the pull; a True answer (rival PR appeared) stops the send."""
    if unit not in READY:
        sha, _ = main_head()
        api("POST", f"repos/{FORK}/git/refs", {"ref": f"refs/heads/{unit}", "sha": sha}); READY.add(unit)
    g = None
    if gate:   # the final rival check runs while the file is being committed (saves ~1 s)
        g = threading.Thread(target=lambda: _gate.__setitem__(unit, gate())); g.start()
    put_file(unit, path, content)
    if g: g.join(); 
    if g and _gate.pop(unit, True): return None
    s, p = api("POST", f"repos/{UP}/pulls", {"title": unit, "head": f"{US}:{unit}", "base": "main", "body": f"Lease: {lease_id}\n" if lease_id else ""})
    if s != 201: raise RuntimeError(f"pull {s} {str(p)[:200]}")
    return p["number"]

def close_pr(n, why):
    api("POST", f"repos/{UP}/issues/{n}/comments", {"body": f"Closed by the sender: {why}"})
    return api("PATCH", f"repos/{UP}/pulls/{n}", {"state": "closed"})[0]

if __name__ == "__main__" and "--selftest" in sys.argv:
    t0 = time.time(); main_head(); t1 = time.time()
    c = branch_commit("fastpr-selftest", "notes/fastpr-selftest.txt", "selftest\n", "fastpr selftest"); t2 = time.time()
    d = api("DELETE", f"repos/{FORK}/git/refs/heads/fastpr-selftest")[0]
    print(f"main {t1-t0:.2f}s  tree+commit+ref {t2-t1:.2f}s  commit {c[:10]}  ref deleted {d}")
