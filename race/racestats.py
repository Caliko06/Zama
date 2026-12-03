#!/usr/bin/env python3
"""racestats.py: the two measurements every L-lib race decision on 2026-12-03 rests on. Needs `gh` (authenticated) and curl.

  python3 racestats.py share 2026-12-03T16:30:00Z 2026-12-03T17:15:00Z
      per L-lib unit with a PR in the window: who merged, leased (L) or not (u), and whether the merged PR was the FIRST one.
      2026-12-03 result: 354/357 merged PRs were the first PR; ovolee37 merged 63 unleased. => the race is "first PR", not "lease".
      Use windows that ended >= 40 min ago: merges land 14-33 min after the PR.

  python3 racestats.py lag 9540 9640 2026-12-03T17:10:00Z
      for L-lib ids lo..hi with PRs created since <since>: per handle that opened the FIRST PR, seconds from posted_at to it.
      2026-12-03 result: grayboywilliams p10 69 s / min 56 s, ovolee37 p10 96 s, us 140 s (board-driven) -> 62 s (feed+lease).
"""
import collections, json, statistics, subprocess, sys
from datetime import datetime

def prs(created):
    q = ('query($c:String){search(query:"repo:open-goat/pequalnp-proofs is:pr L-lib in:title created:%s",type:ISSUE,first:100,after:$c)'
         '{pageInfo{hasNextPage endCursor} nodes{... on PullRequest{title author{login} createdAt mergedAt state body}}}}') % created
    out, c = [], None
    while True:
        a = ["gh", "api", "graphql", "-f", "query=" + q] + (["-f", "c=" + c] if c else [])
        d = json.loads(subprocess.run(a, capture_output=True, text=True).stdout)["data"]["search"]
        out += d["nodes"]
        if not d["pageInfo"]["hasNextPage"] or len(out) >= 1000: return out   # GitHub search stops at 1000
        c = d["pageInfo"]["endCursor"]

def by_unit(ps):
    u = collections.defaultdict(list)
    for p in ps:
        if p.get("title", "").startswith("L-lib-"): u[p["title"]].append(p)
    for v in u.values(): v.sort(key=lambda p: p["createdAt"])
    return u

def share(a, b):
    u = by_unit(prs(f"{a}..{b}")); win = collections.Counter(); ours = collections.Counter()
    for t, ps in u.items():
        m = [p for p in ps if p["mergedAt"]]
        if m: win[(m[0]["author"]["login"], "L" if "Lease:" in (m[0]["body"] or "") else "u", "first" if m[0] is ps[0] else "NOT-first")] += 1
        for p in ps:
            if p["author"]["login"] == "Caliko06": ours[("L" if "Lease:" in (p["body"] or "") else "u", p["state"])] += 1
    print(f"{len(u)} units; merged PR by (handle, lease, first?):")
    for k, v in win.most_common(12): print(f"  {v:4} {k}")
    print("ours (lease, state):", dict(ours))

def lag(lo, hi, since):
    first = {t: ps[0] for t, ps in by_unit(prs(f">={since}")).items() if lo <= int(t[6:]) <= hi}
    out = collections.defaultdict(list)
    for t, p in first.items():
        r = json.loads(subprocess.run(["curl", "-s", "-m", "10", f"https://pequalnp.com/desk/row?gap={t}"], capture_output=True, text=True).stdout or "{}")
        pa = ((r.get("gaps") or [{}])[0]).get("posted_at")
        if pa: out[p["author"]["login"]].append((datetime.fromisoformat(p["createdAt"][:19]) - datetime.fromisoformat(pa[:19])).total_seconds())
    for a, v in sorted(out.items(), key=lambda kv: -len(kv[1])):
        v.sort(); print(f"{a:18} first on {len(v):3}  posted->PR p10 {v[len(v)//10]:5.0f}s  median {statistics.median(v):5.0f}s  min {v[0]:5.0f}s")

if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "share": share(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 5 and sys.argv[1] == "lag": lag(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    else: sys.exit(__doc__)
