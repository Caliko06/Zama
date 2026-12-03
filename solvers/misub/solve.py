#!/usr/bin/env python3
"""misubgen.py <row.json> <out_dir>: "Eight-vertex <edges>: MIS partial function has a monotone circuit with at most N ANDs".
SAT (kissat) search for a WellFormed AndCountCircuit n with <= N gates that is false on every maximal independent set I and
true on every I+u (u not in I); emits the explicit circuit closed by `decide +kernel`. Exit nonzero when UNSAT / no circuit."""
import json, os, re, subprocess, sys, tempfile

TAIL = re.compile(
    r"; ∃ C : PEqualNP\.AndCount\.AndCountCircuit (\d+), C\.WellFormed ∧ C\.size ≤ (\d+) ∧ ∀ I : Finset \(Fin (\d+)\), "
    r"\(\(∀ a ∈ I, ∀ b ∈ I, ¬ adj a b\) ∧ \(∀ u : Fin \d+, u ∉ I → ∃ a ∈ I, adj u a\)\) → C\.eval I = false ∧ "
    r"∀ u : Fin \d+, u ∉ I → C\.eval \(insert u I\) = true$")
HEAD = re.compile(r"^let adj : Fin (\d+) → Fin \d+ → Prop := fun a b => (.*)$")


def solve(n, adj, mis, S, timeout):
    pts_f = [frozenset(I) for I in mis]
    pts_t = sorted({frozenset(I) | {u} for I in mis for u in range(n) if u not in I}, key=sorted)
    pts = [(P, False) for P in pts_f] + [(P, True) for P in pts_t]
    cnt = [0]
    cls = []

    def nv():
        cnt[0] += 1
        return cnt[0]

    lv = [[nv() for _ in range(n)] for _ in range(S)]
    rv = [[nv() for _ in range(n)] for _ in range(S)]
    lg = [[nv() for _ in range(i)] for i in range(S)]
    rg = [[nv() for _ in range(i)] for i in range(S)]
    og = [nv() for _ in range(S)]

    def AND(a, b):
        x = nv(); cls.extend([[-x, a], [-x, b], [x, -a, -b]]); return x

    def OR(lits):
        x = nv(); cls.append([-x] + lits)
        for l in lits:
            cls.append([x, -l])
        return x

    for P, want in pts:
        g = []
        for i in range(S):
            sides = []
            for V, G in ((lv, lg), (rv, rg)):
                lits = [V[i][v] for v in P] + [AND(G[i][j], g[j]) for j in range(i)]
                sides.append(OR(lits) if lits else None)
            if sides[0] is None or sides[1] is None:
                x = nv(); cls.append([-x])
            else:
                x = AND(sides[0], sides[1])
            g.append(x)
        o = OR([AND(og[j], g[j]) for j in range(S)]) if S else None
        if o is None:
            if want:
                return None
            continue
        cls.append([o] if want else [-o])
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
        f.write(f"p cnf {cnt[0]} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")
        fn = f.name
    try:
        r = subprocess.run(["kissat", "-q", fn], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    finally:
        os.unlink(fn)
    if r.returncode != 10:
        return None
    val = set()
    for line in r.stdout.splitlines():
        if line.startswith("v"):
            val.update(int(x) for x in line.split()[1:] if int(x) > 0)
    t = lambda x: x in val
    C = dict(size=S,
             lv=[[v for v in range(n) if t(lv[i][v])] for i in range(S)],
             rv=[[v for v in range(n) if t(rv[i][v])] for i in range(S)],
             lg=[[j for j in range(i) if t(lg[i][j])] for i in range(S)],
             rg=[[j for j in range(i) if t(rg[i][j])] for i in range(S)],
             og=[j for j in range(S) if t(og[j])])
    return C


def ev(C, U):
    g = []
    for i in range(C["size"]):
        s = [any(v in U for v in C[a][i]) or any(g[j] for j in C[b][i]) for a, b in (("lv", "lg"), ("rv", "rg"))]
        g.append(s[0] and s[1])
    return any(g[j] for j in C["og"])


def fs(xs, k):
    return "(∅ : Finset (Fin %d))" % k if not xs else "({%s} : Finset (Fin %d))" % (", ".join(map(str, xs)), k)


def main():
    row = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    if "gaps" in row or "checked" in row:
        row = (row.get("gaps") or row.get("checked"))[0]
    st = " ".join(row["statement"].split())
    k = st.index("; ∃ C")
    mh, mt = HEAD.match(st[:k]), TAIL.match(st[k:])
    if not mh or not mt:
        sys.exit("SKIP: another shape")
    n = int(mh[1])
    if {int(mt[1]), int(mt[3]), n} != {n}:
        sys.exit("SKIP: mismatched n")
    N = int(mt[2])
    pairs = re.findall(r"\(a\.val = (\d+) ∧ b\.val = (\d+)\)", mh[2])
    if " ∨ ".join(f"(a.val = {a} ∧ b.val = {b})" for a, b in pairs) != mh[2]:
        sys.exit("SKIP: adj shape")
    adj = [set() for _ in range(n)]
    for a, b in pairs:
        adj[int(a)].add(int(b))
    mis = []
    for m in range(1 << n):
        I = [i for i in range(n) if m >> i & 1]
        if any(b in adj[a] for a in I for b in I):
            continue
        if all(any(a in adj[u] for a in I) for u in range(n) if u not in I):
            mis.append(I)
    if len(mis) > 1 << N:
        sys.exit(f"FALSE: |MIS|={len(mis)} > 2^{N} (|MIS| <= 2^size lemma); twin side is true")
    budget = int(os.environ.get("MISUB_TIMEOUT", "240"))
    C = solve(n, adj, mis, N, budget)   # unused gates are free, so SAT at N <=> some circuit with <= N gates
    if C == "TIMEOUT":
        sys.exit(f"TIMEOUT at S={N}")
    if not C:
        sys.exit(f"UNSAT: no circuit with <= {N} ANDs")
    for I in mis:
        assert not ev(C, set(I)) and all(ev(C, set(I) | {u}) for u in range(n) if u not in I)
    S = C["size"]
    vec = lambda key, kk: "![" + ", ".join(fs(x, kk) for x in C[key]) + "]" if S else "Fin.elim0"
    uid = row["id"].replace("-", "_")
    body = f"""import PEqualNP.Defs

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem {row['module']} :
    {st} := by
  dsimp only
  exact ⟨{{
      size := {S},
      leftVars := {vec('lv', n)},
      leftGates := {vec('lg', S)},
      rightVars := {vec('rv', n)},
      rightGates := {vec('rg', S)},
      outVars := ∅,
      outGates := {fs(C['og'], S)} }}, by unfold PEqualNP.AndCount.AndCountCircuit.WellFormed; decide +kernel, by decide +kernel, by decide +kernel⟩
"""
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, uid + ".lean")
    open(path, "w").write(body)
    print(f"OK {path} k={S}")


if __name__ == "__main__":
    main()
