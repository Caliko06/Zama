#!/usr/bin/env python3
"""misrefgen.py <row.json> <out_dir>: refute "Eight-vertex <edges>: MIS partial function needs more than N monotone ANDs"
(¬ (let adj ...; ∃ C : AndCountCircuit n, C.WellFormed ∧ C.size ≤ N ∧ ...)) when |MIS(G)| > 2^N.
Generic lemma sol/templates/misref.lean (|MIS| <= 2^C.size) + exact MIS finset checked by decide.
Prints `OK <path> k=0`, else exits nonzero (SKIP)."""
import json, os, re, sys

STMT = re.compile(
    r"¬ \(let adj : Fin (\d+) → Fin \d+ → Prop := (fun a b => .+?); "
    r"∃ C : PEqualNP\.AndCount\.AndCountCircuit (\d+), C\.WellFormed ∧ C\.size ≤ (\d+) ∧ "
    r"∀ I : Finset \(Fin \d+\), \(\(∀ a ∈ I, ∀ b ∈ I, ¬ adj a b\) ∧ \(∀ u : Fin \d+, u ∉ I → ∃ a ∈ I, adj u a\)\) → "
    r"C\.eval I = false ∧ ∀ u : Fin \d+, u ∉ I → C\.eval \(insert u I\) = true\)"
)
PAIR = re.compile(r"\(a\.val = (\d+) ∧ b\.val = (\d+)\)")


def main():
    row = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    if "gaps" in row or "checked" in row:
        lst = row.get("gaps") or row.get("checked")
        uid_m = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next((g for g in lst if uid_m is None or g["id"] == uid_m[1]), lst[0])
    st = " ".join(row["statement"].split())
    m = STMT.fullmatch(st)
    if not m:
        sys.exit("SKIP: another shape")
    n, lam, n2, N = int(m[1]), m[2], int(m[3]), int(m[4])
    if n2 != n:
        sys.exit("SKIP: mismatched n")
    body = lam[len("fun a b => "):]
    pairs = PAIR.findall(body)
    if " ∨ ".join(f"(a.val = {a} ∧ b.val = {b})" for a, b in pairs) != body:
        sys.exit("SKIP: adj body not a plain pair disjunction")
    adj = [set() for _ in range(n)]
    for a, b in pairs:
        adj[int(a)].add(int(b))
    mis = []
    for mask in range(1 << n):
        I = [i for i in range(n) if mask >> i & 1]
        if any(v in adj[u] for u in I for v in I):
            continue
        if all(any(v in adj[u] for v in I) for u in range(n) if u not in I):
            mis.append(I)
    if len(mis) <= (1 << N):
        sys.exit(f"SKIP: |MIS|={len(mis)} <= 2^{N}")
    if set().union(*map(set, mis)) != set(range(n)):
        sys.exit("SKIP: MISs do not cover all vertices")
    uid = row["id"].replace("-", "_")
    here = os.path.dirname(os.path.abspath(__file__))
    head = open(os.path.join(here, "templates", "misref.lean")).read().replace("__UID__", uid)
    M = "({" + ", ".join("({" + ", ".join(map(str, I)) + f"}} : Finset (Fin {n}))" for I in mis) + f"}} : Finset (Finset (Fin {n})))"
    tail = f"""
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.{uid} :
    {st} := by
  exact PEqualNP.Outside.{uid}_aux.refute_of_mis (N := {N}) ({lam})
    {M}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, uid + ".lean")
    open(path, "w").write(head + tail)
    print(f"OK {path} k=0")


if __name__ == "__main__":
    main()
