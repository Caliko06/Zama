#!/usr/bin/env python3
import json, os, re, subprocess, sys
GEN = os.path.expanduser("~/Sessions/pnp-10x/fam2/t2/gen_t2.py")
if not os.path.isfile(GEN):
    print("missing gen_t2.py", file=sys.stderr)
    sys.exit(1)
rj, out = sys.argv[1], sys.argv[2]
row = json.load(open(rj))
if isinstance(row.get("gaps"), list) and row["gaps"]:
    row = row["gaps"][0]
uid = str(row.get("id") or "L-meta-0")
os.makedirs(out, exist_ok=True)
path = os.path.join(out, uid.replace("-", "_") + ".lean")
for _ in range(4):
    r = subprocess.run([sys.executable, GEN, rj, path], capture_output=True, text=True)
    m = re.search(r"^OK\s+\S+\s+k=(\d+)", r.stdout, re.M)
    if r.returncode == 0 and m and os.path.isfile(path):
        print(f"OK {path} k=0")
        raise SystemExit(0)
sys.exit("FAIL gen_t2: " + (r.stdout + r.stderr)[-200:])
