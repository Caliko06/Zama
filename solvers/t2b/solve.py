#!/usr/bin/env python3
"""t2b: "Table T: for the monotone six-input f with table HI * 2^32 + LO: ..." (prove units).
Vendored generator vendor/gen_t2.py: sa6_dec (simulated annealing over monotone circuits, several seeds) finds a witness,
v4_gen certifies the lower side, gen_dir3/leansearch emit the Lean proof. Prints `OK <path> k=0`."""
import json, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
row = json.load(open(sys.argv[1])); out = sys.argv[2]; os.makedirs(out, exist_ok=True)
gap = row["gaps"][0] if isinstance(row.get("gaps"), list) and row["gaps"] else row
path = os.path.join(out, os.path.basename(gap.get("file") or (gap["id"].replace("-", "_") + ".lean")))
with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f: json.dump({"gaps": [gap]}, f)
r = subprocess.run([sys.executable, os.path.join(HERE, "vendor", "gen_t2.py"), f.name, path], capture_output=True, text=True)
os.unlink(f.name); sys.stderr.write(r.stderr[-2000:])
if r.returncode == 0 and os.path.isfile(path): print(f"OK {path} k=0")
else: sys.stderr.write(r.stdout[-1000:]); sys.exit(1)
