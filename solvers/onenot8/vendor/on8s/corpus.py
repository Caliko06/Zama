import sys, re, subprocess, json
S = sys.argv[1]
tree = [l.split() for l in open(S + "/tree.txt")]
p = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
out = []
for sha, path in tree:
    p.stdin.write((sha + "\n").encode()); p.stdin.flush()
    hdr = p.stdout.readline().split(); data = p.stdout.read(int(hdr[2])); p.stdout.read(1)
    if b"signedImpossible" not in data: continue
    t = data.decode()
    i = t.rfind("\ntheorem PEqualNP.Outside.L_meta_")
    if i < 0 or "∀ (gates" not in t[i:i+200]: continue
    m = re.search(r"(\d+) ≤ gates\.length", t[i:]); M = int(m.group(1)) if m else None
    e = re.search(r"decide \(∃ i < \(\[([0-9, ]+)\] : List ℕ\)", t[i:]); fl = [int(v) for v in e.group(1).split(",")]
    gid = path.split("/")[-1][:-5]
    open(f"{S}/ref/{gid}.lean", "w").write(t)
    out.append({"id": gid, "M": M, "edges": list(zip(fl[0::2], fl[1::2])), "lines": t.count("\n"), "path": f"{S}/ref/{gid}.lean"})
json.dump(out, open(S + "/ref/index.json", "w"), indent=0)
import collections; print(len(out), collections.Counter(x["M"] for x in out))
