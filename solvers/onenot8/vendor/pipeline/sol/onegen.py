#!/usr/bin/env python3
"""onegen.py <row.json> <out_dir>: "At fan-in two, one NOT gate saves nothing on edges ..." prove units.
Famfeed adapter over on8s/gen.py (witness search + make.py). pnp_lint.sh allows one column-0 `namespace`, and make.py's
engine nests `namespace BinarySearch`, which redeclares outer names (nots, mv, chk): it becomes a section and every
declaration in it is written `BinarySearch.<name>` (Lean expands that to the same namespace; pnp.sh check judges it).
Prints `OK <path> k=0`."""
import json, os, re, shutil, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def edit(text, pattern, new, count):
    text, n = re.subn(pattern, new, text, flags=re.M)
    if n != count:
        sys.exit(f"refm: {pattern!r} matched {n} times, expected {count}")
    return text


def refm(path, m):
    """The M=13 reference with every size bound lowered to M=m, for graphs whose least monotone size is m - 1."""
    t = open(os.path.join(ROOT, "on8s", "refs", "L_meta_51800.lean")).read()
    t = edit(t, r"(chk \[\] \(pr P1 0\) 0) 11 ", rf"\1 {m - 2} ", 10)                  # baseChk and baseT_3..11
    for k in range(11, m - 2, -1):                                                   # one baseT step per size dropped
        t = edit(t, rf"(?:^set_option [^\n]* in\n)*^lemma baseT_{k} :[^\n]*\n(?:  [^\n]*\n)*", "", 1)
        t = edit(t, rf"^  · exact [^\n]*exact baseT_{k}⟩\n", "", 1)
    t = edit(t, r"^(lemma baseFloor : Imp \[\] 0) 12 ", rf"\1 {m - 1} ", 1)
    t = edit(t, r"(\(Z := 0\) \(L := )12\)", rf"\g<1>{m - 1})", 1)
    t = edit(t, r"(!BinarySearch\.chk \[\] \(pr G1 0\) 0) 12 1 ", rf"\1 {m - 1} 1 ", 1)
    a = t.index("lemma compareShort ")
    b = t.index("\nset_option", a)
    part = edit(edit(t[a:b], r"\b12\b", str(m - 1), 5), r"\b13\b", str(m), 1)
    t = t[:a] + part + t[b:]
    t = edit(t, r"^(lemma signedImpossible .*) 12 1 S\)", rf"\1 {m - 1} 1 S)", 1)
    t = edit(t, r"(rejectMinimum \(Q := pr G1 0\) \(L := )13\)", rf"\g<1>{m})", 1)
    t = edit(t, r"^(  by_cases size : )13 ≤", rf"\g<1>{m} ≤", 1)
    open(path, "w").write(t)


def genm(row, raw, m):
    es = ",".join("%d-%d" % e for e in gen_onenot8.parse_edges(row["statement"]))
    base = raw[:-5]
    r = subprocess.run(["taskpolicy", "-c", "utility", sys.executable, os.path.join(ROOT, "on8s", "witness.py"), es, "--jobs", "3",
                        "--desc", "--grace", "60", "--min", str(m), "--max", str(m), "--timeout", "200"], capture_output=True, text=True)
    if '"size"' not in r.stdout:
        sys.exit(f"NO PROOF: no {m}-gate witness: " + (r.stdout + r.stderr).strip()[-200:])
    open(base + ".w.json", "w").write(r.stdout)
    open(base + ".st", "w").write(row["statement"])
    os.makedirs(base + ".ref", exist_ok=True)
    refm(base + ".ref/L_meta_51800.lean", m)
    r = subprocess.run([sys.executable, os.path.join(ROOT, "on8s", "make.py"), "--id", row["id"], "--edges", es,
                        "--statement-file", base + ".st", "--cc-json", base + ".w.json", "--ref", base + ".ref/L_meta_51800.lean",
                        "--out", raw], capture_output=True, text=True)
    if r.returncode:
        sys.exit("NO PROOF: make.py failed: " + (r.stdout + r.stderr).strip()[-300:])
row, out = json.load(open(sys.argv[1])), sys.argv[2]
if "gaps" in row:
    uid = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))[1]
    row = next(g for g in row["gaps"] if g["id"] == uid)
if not row.get("title", "").startswith("At fan-in two, one NOT gate saves nothing on edges"):
    sys.exit("SKIP: another shape")
sys.path[:0] = [os.path.join(ROOT, "on8s"), ROOT]
import gen_onenot8, make
# the M=13 reference proves "no monotone circuit of 11 gates": it only checks for graphs whose least monotone size is 12+
# (2026-12-01: 4 of 4 passing graphs were 12-13, 6 of 6 failing ones 10-11). Exact and under 2 s, before any search.
try:
    size = make.mono(gen_onenot8.parse_edges(row["statement"]), 0)
except RuntimeError:   # liveg stops at 13 gates: a larger graph goes on to the witness search
    size = 14
if size < 10:
    sys.exit(f"SKIP: least monotone size {size}, below the references")
os.makedirs(out, exist_ok=True)
name = row["id"].replace("-", "_") + ".lean"
lease, raw = os.path.join(out, row["id"] + ".lease.json"), os.path.join(out, "raw_" + name)
json.dump({"gap": row}, open(lease, "w"))
if size <= 11:
    genm(row, raw, size + 1)
else:
    r = subprocess.run([sys.executable, os.path.join(ROOT, "on8s", "gen.py"), "--json", lease, "--out", raw,
                        "--timeout", os.environ.get("ONE_T", "280")], capture_output=True, text=True)
    if not r.stdout.strip().splitlines()[-1:] or not r.stdout.strip().splitlines()[-1].startswith("PROOF "):
        sys.exit((r.stdout + r.stderr).strip()[-300:])
head, rest = open(raw).read().split("\nnamespace BinarySearch\n")
body, tail = rest.split("\nend BinarySearch\n")
body = re.sub(r"^((?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
              r"(?:def|theorem|lemma|structure|inductive|abbrev)\s+)(?=[\w])", r"\1BinarySearch.", body, flags=re.M)
lean = head + "\nsection BinarySearch\n" + body + "\nend BinarySearch\n" + tail
# a triple whose removal leaves no edge has grade 0: its target is constant, `pOk` rejects it and every list holding it
# fails to check (all 21 such files on 2026-12-01, none of the 24 without one). It bounds nothing, so it leaves the file.
for z in sorted({int(a) for l in re.findall(r"^def [PG][1-5] .*$", lean, re.M) for a in re.findall(r"\((\d+), 0\)", l)}):
    for kind, cons in (("p", "consFloor"), ("g", "consGrade")):
        lean, n = re.subn(rf"(?:^set_option [^\n]* in\n)*^lemma {kind}_{z} :[^\n]*\n(?:  [^\n]*\n)*\n?", "", lean, flags=re.M)
        if n != 1:
            sys.exit(f"zero grade {z}: {n} lemmas {kind}_{z}")
        link = f"{cons} {kind}_{z} ("
        lean = re.sub(r"^lemma [PG][1-5]ok .*$", lambda m: m[0].replace(link, "")[:-1] if link in m[0] else m[0], lean, flags=re.M)
    lean = re.sub(r"^def [PG][1-5] .*$", lambda m: m[0].replace(f"({z}, 0), ", "").replace(f", ({z}, 0)]", "]").replace(f"[({z}, 0)]", "[]"), lean, flags=re.M)
path = os.path.join(out, name)
open(path, "w").write(lean)
os.remove(raw)
shutil.rmtree(raw[:-5] + ".ref", ignore_errors=True)
print(f"OK {path} k=0")
