#!/usr/bin/env python3
"""andcountgen.py <row.json> <out_dir>: Partial-function AND count lower bounds via |MIS(G)| <= 2^C.size.
Instant: generic lemma (sol/templates/andcount.lean) + exact MIS finset verified by `decide`.
Prints `OK <path> k=0`, or SKIP when the statement does not match or |MIS(G)| <= 2^(k-1)."""
import json
import os
import re
import sys

STMT = re.compile(
    r"∀ G : SimpleGraph \(Fin (\d+)\), G\.edgeSet = \{([^}]*)\} → "
    r"∀ C : PEqualNP\.AndCount\.AndCountCircuit (\d+), C\.WellFormed → "
    r"\(∀ I : Finset \(Fin (\d+)\), \(∀ v ∈ I, ∀ w ∈ I, ¬ G\.Adj v w\) → "
    r"\(∀ u, u ∉ I → ∃ v ∈ I, G\.Adj u v\) → C\.eval I = false ∧ "
    r"∀ u, u ∉ I → C\.eval \(insert u I\) = true\) → (\d+) ≤ C\.size"
)


def get_mis(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    mis = []
    for mask in range(1 << n):
        I = [i for i in range(n) if (mask >> i) & 1]
        if any(v in adj[u] for u in I for v in I):
            continue
        if all(any(v in adj[u] for v in I) for u in range(n) if u not in I):
            mis.append(tuple(I))
    return mis


def main():
    row = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    if "gaps" in row:
        uid_m = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next(g for g in row["gaps"] if uid_m is None or g["id"] == uid_m[1])
    st = " ".join(row["statement"].split())
    m = STMT.fullmatch(st)
    if not m:
        sys.exit("SKIP: another shape")
    n1, edges_str, n2, n3, k_str = m.groups()
    n, k = int(n1), int(k_str)
    if int(n2) != n or int(n3) != n:
        sys.exit("SKIP: mismatched n")
    edges = [(int(a), int(b)) for a, b in re.findall(r"s\((\d+),\s*(\d+)\)", edges_str)]
    if k == 0:
        sys.exit("SKIP: trivial k=0")
    mis = get_mis(n, edges)
    if len(mis) <= (1 << (k - 1)):
        sys.exit(f"SKIP: |MIS|={len(mis)} <= 2^({k}-1)={1 << (k - 1)}")
    covered = set().union(*mis)
    if len(covered) != n:
        sys.exit("SKIP: MISs do not cover all vertices")

    uid = row["id"].replace("-", "_")
    here = os.path.dirname(os.path.abspath(__file__))
    head = open(os.path.join(here, "andcount.lean")).read().replace("__UID__", uid)

    edge_finset = "({" + ", ".join(f"s({a}, {b})" for a, b in edges) + f"}} : Finset (Sym2 (Fin {n})))"
    mis_elems = [
        "({" + ", ".join(str(v) for v in I) + f"}} : Finset (Fin {n}))"
        for I in mis
    ]
    mis_finset = "({" + ", ".join(mis_elems) + f"}} : Finset (Finset (Fin {n})))"

    tail = f"""
theorem PEqualNP.Outside.{uid} :
    {st} := by
  intro G hG C _ hC
  exact PEqualNP.Outside.{uid}_aux.size_ge_of_mis_finset
    {edge_finset}
    G (by intro v w; rw [← SimpleGraph.mem_edgeSet, hG]; simp)
    C hC
    {mis_finset}
    (by decide) (by decide) (by decide)
"""
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, uid + ".lean")
    open(path, "w").write(head + tail)
    print(f"OK {path} k=0")


if __name__ == "__main__":
    main()
