#!/usr/bin/env python3
"""autopilot adapter: one leased onenot8 step to a proof file (witness.py, then make.py).
usage: gen.py --json <lease.json> --out FILE [--timeout S]   prints PROOF ... / NO PROOF: ..."""
import argparse, hashlib, json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import gen_onenot8
os.nice(10)  # witness search yields the CPU to the Lean checks, which are what turn into pull requests
ap = argparse.ArgumentParser(); ap.add_argument("--json", required=True); ap.add_argument("--out", required=True)
ap.add_argument("--timeout", type=float, default=1500)
a = ap.parse_args()
g = json.load(open(a.json))["gap"]
edges = gen_onenot8.parse_edges(g["statement"])
es = ",".join("%d-%d" % e for e in edges)
work = os.path.join(HERE, "work"); os.makedirs(work, exist_ok=True)
wf = os.path.join(work, "w_%s.json" % hashlib.sha1(es.encode()).hexdigest()[:12])   # witness cache by edge set
def witness_slot():
    """One of ON8_WITNESS_SLOTS machine-wide witness searches (flock): 8 searches of 3 kissat each put
    the load at 75 on 10 cores and left the Lean checks 35% of a core."""
    import fcntl, time
    k = int(os.environ.get("ON8_WITNESS_SLOTS", "4"))
    while True:
        for i in range(k):
            f = open(os.path.join(work, "wlock.%d" % i), "w")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB); return f, i
            except OSError:
                f.close()
        time.sleep(3)
if not os.path.exists(wf) or "size" not in open(wf).read():
    lock, idx = witness_slot()
    # sum-of-products layer shapes first (fast); some graphs have no such witness: then any shape
    # utility QoS: below the Lean checks, yet still on performance cores (background QoS left kissat 2-3% of a core)
    base = ["taskpolicy", "-c", "utility", sys.executable, os.path.join(HERE, "witness.py"), es, "--jobs", "3"]
    # the first ON8_AIR_SLOTS slots search on the MacBook Air (witness.py copied to ~/on8s-mini; 51808 took
    # 153 s there against 407 s here), so the Mini's cores stay on the Lean checks
    air = os.environ.get("ON8_AIR", "")
    if air and idx < int(os.environ.get("ON8_AIR_SLOTS", "3")):
        base = ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "-o", "IdentitiesOnly=yes", "-i",
                os.path.expanduser(os.environ.get("ON8_AIR_KEY", "~/.ssh/id_ed25519")), air, "KISSAT=~/bin/kissat /usr/bin/python3 ~/on8s-mini/witness.py", es, "--jobs", "3"]
    r = subprocess.run(base + ["--desc", "--grace", "150", "--min", "13", "--max", "15", "--timeout", str(int(a.timeout * 0.3))], capture_output=True, text=True)
    if '"size"' not in r.stdout:
        # no sum-of-products circuit of 13-15 gates (7 of 12 searches here): try 16, the size of the one merged
        # M=16 proof (L-meta-52436, crispaceo, PR #56585), whose file make.py takes as the reference
        r = subprocess.run(base + ["--min", "16", "--max", "16", "--timeout", str(int(a.timeout * 0.6))], capture_output=True, text=True)
    open(wf, "w").write(r.stdout)
w = json.load(open(wf))
if "size" not in w:
    print("NO PROOF: no monotone witness of at most 15 gates found (%s)" % w.get("error")); sys.exit(0)
sf = os.path.join(work, g["id"] + ".st"); open(sf, "w").write(g["statement"])
r = subprocess.run([sys.executable, os.path.join(HERE, "make.py"), "--id", g["id"], "--edges", es, "--statement-file", sf,
                    "--cc-json", wf, "--index", os.path.join(HERE, "refs", "index.json"), "--out", a.out], capture_output=True, text=True)
if r.returncode:
    print("NO PROOF: make.py failed: " + (r.stdout + r.stderr).strip()[-300:]); sys.exit(0)
print("PROOF %s (M=%d)" % (a.out, w["size"]))
