#!/usr/bin/env python3
"""One leased onenot8 unit to a pull request: witness, proof file, official check, gate, submit.
usage: run.py L-meta-N --cc-json W [--submit] [--override Z:L,...]
A refuted grade lemma (p_Z / g_Z / strongZ) is reported with its Z so the caller can lower it."""
import argparse, json, os, re, resource, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.expanduser(os.environ.get("PNP_REPO", "~/pnp-claude"))
sys.path.insert(0, os.path.dirname(HERE))
import gen_onenot8, gate
ap = argparse.ArgumentParser()
ap.add_argument("gid"); ap.add_argument("--cc-json", required=True)
ap.add_argument("--submit", action="store_true"); ap.add_argument("--override", default="")
ap.add_argument("--index", default=os.environ.get("ON8_INDEX"))
a = ap.parse_args()
lease = json.load(open(os.path.join(REPO, ".pnp", a.gid + ".json")))["gap"]
st = lease["statement"]
edges = gen_onenot8.parse_edges(st)
work = os.path.join(HERE, "work"); os.makedirs(work, exist_ok=True)
sf = os.path.join(work, a.gid + ".st"); open(sf, "w").write(st)
out = os.path.join(REPO, lease["file"])
# submit wants a tree with only this unit's file: back to main, park other untracked proof files
subprocess.run(["git", "checkout", "-q", "main"], cwd=REPO)
park = os.path.join(work, "parked"); os.makedirs(park, exist_ok=True)
st = subprocess.run(["git", "status", "--porcelain", "--untracked-files=all"], cwd=REPO, capture_output=True, text=True).stdout
for line in st.splitlines():
    f = line[3:]
    if line.startswith("?? ") and f.startswith("lean/PEqualNP/Outside/") and f != lease["file"]:
        os.replace(os.path.join(REPO, f), os.path.join(park, os.path.basename(f)))
r = subprocess.run([sys.executable, os.path.join(HERE, "make.py"), "--id", a.gid, "--edges", ",".join("%d-%d" % e for e in edges),
                    "--statement-file", sf, "--cc-json", a.cc_json, "--index", a.index, "--out", out, "--override", a.override],
                   capture_output=True, text=True)
print(r.stdout.strip() or r.stderr.strip()[-500:])
if r.returncode:
    sys.exit(1)
env = dict(os.environ, PNP_MODEL="claude-opus-5-5")
t0 = time.time()
c = subprocess.run(["tools/pnp.sh", "check", a.gid], cwd=REPO, capture_output=True, text=True, env=env, timeout=4000)
secs = time.time() - t0
# CPU seconds of the build: wall time on this shared machine overstates the 2-core authoritative check
cpu = resource.getrusage(resource.RUSAGE_CHILDREN).ru_utime
log = c.stdout + c.stderr
open(os.path.join(work, a.gid + ".check.log"), "w").write(log)
bad = sorted(set(re.findall(r"error: .*?(?:p_|g_|strong|testGrade|pass)(\d+)", log)))
print("CHECK exit %d in %ds wall, %ds cpu; last: %s" % (c.returncode, secs, cpu, log.strip().splitlines()[-1][:200] if log.strip() else ""))
if c.returncode:
    errs = [l for l in log.splitlines() if "error" in l][:6]
    print("ERRORS:", *errs, sep="\n  ")
    sys.exit(2)
p = gate.problems(REPO, a.gid, build_secs=cpu, budget_secs=1500)
print("GATE:", p or "GO")
if p or not a.submit:
    sys.exit(0 if not p else 3)
s = subprocess.run(["tools/pnp.sh", "submit", a.gid], cwd=REPO, capture_output=True, text=True, env=env, timeout=900)
print("SUBMIT exit %d: %s" % (s.returncode, (s.stdout + s.stderr).strip()[-600:]))
