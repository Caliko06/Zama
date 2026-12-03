#!/usr/bin/env python3
"""rivals.py [hours] [--json]: who is winning right now, and how.

Rank every handle by merged units in the window (GitHub), split by lane, sample the
newest files of the top handles and name the proof shape they use. The point is to copy
what wins the same day it wins, not to describe the arena in prose.

Output: one table on stdout, and pipeline/rivals_state.json for the pipeline to read.
Needs: gh (authenticated), python3. No other dependency.
"""

import collections
import datetime
import json
import os
import subprocess
import sys

REPO = "open-goat/pequalnp-proofs"
SELF = "Caliko06"
STATE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "rivals_state.json")


def gh(*args):
    r = subprocess.run(["gh", *args], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"gh {' '.join(args)} failed: {r.stderr.strip()[:200]}")
    return r.stdout


def gh_json(*args):
    return json.loads(gh(*args))


def now_utc():
    return datetime.datetime.now(datetime.timezone.utc).replace(tzinfo=None)


def ts(s):
    return datetime.datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ")


def merged_prs(hours):
    """Merged PRs created inside the window, newest first. Pages until the window is covered."""
    cutoff = now_utc() - datetime.timedelta(hours=hours)
    out = []
    for page in range(1, 21):
        rows = gh_json(
            "api",
            f"repos/{REPO}/pulls?state=closed&sort=created&direction=desc&per_page=100&page={page}",
        )
        if not rows:
            break
        for pr in rows:
            if not pr.get("merged_at"):
                continue
            created = ts(pr["created_at"])
            if created < cutoff:
                return out
            out.append(
                {
                    "number": pr["number"],
                    "handle": pr["user"]["login"],
                    "title": pr["title"],
                    "merged_at": pr["merged_at"],
                    "created_at": pr["created_at"],
                    "sha": pr["merge_commit_sha"] or pr["head"]["sha"],
                }
            )
        if len(rows) < 100:
            break
    return out


def lane(title):
    parts = title.split("-")
    return "-".join(parts[:2]) if len(parts) > 2 else "?"


def shape_of(pr):
    """The proof shape of one merged file, counted, not described."""
    files = gh_json("api", f"repos/{REPO}/pulls/{pr['number']}/files")
    lean = [f for f in files if f["filename"].endswith(".lean")]
    if not lean:
        return None
    path = lean[0]["filename"]
    raw = gh_json("api", f"repos/{REPO}/contents/{path}?ref={pr['sha']}")
    import base64

    src = base64.b64decode(raw["content"]).decode("utf-8", "replace")
    return {
        "path": path,
        "lines": len(src.splitlines()),
        "bytes": len(src),
        "kernel_decide": src.count("decide +kernel"),
        "plain_decide": src.count("decide\n") + src.count("decide "),
        "native_decide": src.count("native_decide"),
        "match": src.count("match "),
        "let_pattern": src.count("let ("),
        "refine": src.count("refine"),
        "imports": [l.split()[1] for l in src.splitlines() if l.startswith("import")],
    }


def model_mix(hours):
    """Submissions per model, straight from the desk, summed over the window."""
    r = subprocess.run(
        ["curl", "-s", "-m", "20", f"https://pequalnp.com/desk/stats?hours={max(1, hours)}"],
        capture_output=True,
        text=True,
    )
    if r.returncode or not r.stdout.strip():
        return {}
    try:
        d = json.loads(r.stdout)
    except json.JSONDecodeError:
        return {}
    tot = collections.Counter()
    for h in d.get("hours") or []:
        for k, v in (h.get("models_submitted") or {}).items():
            if isinstance(v, int):
                tot[k] += v
    return dict(tot.most_common(8))


def main():
    hours = 4
    as_json = "--json" in sys.argv
    for a in sys.argv[1:]:
        if a.isdigit():
            hours = int(a)
    prs = merged_prs(hours)
    per = collections.defaultdict(lambda: {"units": 0, "lanes": collections.Counter(), "first": None, "last": None, "numbers": []})
    for pr in prs:
        e = per[pr["handle"]]
        e["units"] += 1
        e["lanes"][lane(pr["title"])] += 1
        e["numbers"].append(pr["number"])
        t = ts(pr["merged_at"])
        e["first"] = t if e["first"] is None or t < e["first"] else e["first"]
        e["last"] = t if e["last"] is None or t > e["last"] else e["last"]

    ranked = sorted(per.items(), key=lambda kv: -kv[1]["units"])
    out = {"generated_at": now_utc().isoformat() + "Z", "window_hours": hours, "total_merged": len(prs), "handles": {}}
    for handle, e in ranked:
        span = max(1.0, (e["last"] - e["first"]).total_seconds() / 60)
        out["handles"][handle] = {
            "units": e["units"],
            "per_min": round(e["units"] / span, 2),
            "lanes": dict(e["lanes"]),
            "first": e["first"].isoformat() + "Z",
            "last": e["last"].isoformat() + "Z",
        }

    # Proof shape of the two best handles that are not us: what to copy, exactly.
    shapes = {}
    for handle, _ in ranked[:3]:
        if handle == SELF:
            continue
        nums = out["handles"][handle]
        sample = next((p for p in prs if p["handle"] == handle), None)
        if sample:
            try:
                shapes[handle] = shape_of(sample)
            except SystemExit as e:
                shapes[handle] = {"error": str(e)}
        if len(shapes) == 2:
            break
    out["shapes"] = shapes
    out["models"] = model_mix(min(6, max(1, hours)))

    with open(STATE, "w") as f:
        json.dump(out, f, indent=1)

    if as_json:
        print(json.dumps(out, indent=1))
        return

    print(f"rivals: {len(prs)} merged in {hours}h, {len(out['handles'])} handles  ({out['generated_at']})")
    ours = out["handles"].get(SELF, {}).get("units", 0)
    print(f"{'handle':22s} {'units':>6s} {'/min':>6s}  lanes")
    for handle, h in list(out["handles"].items())[:8]:
        mark = "  <= us" if handle == SELF else ""
        print(f"{handle:22s} {h['units']:6d} {h['per_min']:6.2f}  {h['lanes']}{mark}")
    print(f"ours: {ours} units, top rival: {ranked[0][1]['units'] if ranked else 0}")
    for handle, s in shapes.items():
        if s and "error" not in s:
            print(
                f"shape {handle}: {s['lines']} lines, kernel_decide={s['kernel_decide']}, "
                f"match={s['match']}, let_pattern={s['let_pattern']}, refine={s['refine']}"
            )
    if out["models"]:
        print("models submitting:", ", ".join(f"{k} {v}" for k, v in out["models"].items()))


if __name__ == "__main__":
    main()
