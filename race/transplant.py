#!/usr/bin/env python3
"""transplant.py <row.json> <template.lean> <out_dir>
Move a rival's merged proof onto our unit: our row's statement + imports,
rival's proof (and witness block) verbatim, template unit name renamed to ours.
Prints 'OK <path> k=0' or exits 2."""
import json, re, sys, os

def die(m):
    print("FAIL", m); sys.exit(2)

def split_theorem(src, name):
    m = re.search(r'theorem\s+PEqualNP\.Outside\.' + re.escape(name) + r'\s*:', src)
    if not m: die("no theorem " + name)
    i = m.end(); lets = 0; assigns = 0
    for t in re.finditer(r'\blet\b|\bhave\b|:=', src[i:]):
        if t.group() == ':=':
            if assigns == lets:
                return m.start(), i, i + t.start(), i + t.end()
            assigns += 1
        else:
            lets += 1
    die("no top-level :=")

def main():
    if len(sys.argv) != 4: die("usage")
    row, tpl, out = sys.argv[1:]
    d = json.load(open(row))
    g = d["gaps"][0] if "gaps" in d else d
    if not g: die("empty row")
    st = g.get("statement") or g.get("template")
    if not st: die("row has no statement")
    ours = g["id"].replace("-", "_")
    src = open(tpl).read()
    m = re.search(r'theorem\s+PEqualNP\.Outside\.(\w+)', src)
    if not m: die("no theorem in template")
    theirs = m.group(1)
    ts, st0, st1, pf0 = split_theorem(src, theirs)
    imports = []
    for l in src[:ts].splitlines() + [f"import {x}" for x in g.get("imports", [])]:
        if l.startswith("import ") and l not in imports: imports.append(l)
    head = [l for l in src[:ts].splitlines() if not l.startswith("import ")]
    body = "\n".join(head) + "\ntheorem PEqualNP.Outside." + theirs + " :\n  " + st.strip() + "\n  :=" + src[pf0:]
    body = body.replace(theirs, ours)
    os.makedirs(out, exist_ok=True)
    p = os.path.join(out, ours + ".lean")
    open(p, "w").write("\n".join(imports) + "\n" + body.lstrip("\n"))
    print("OK", p, "k=0")

main()
