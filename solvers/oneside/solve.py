#!/usr/bin/env python3
"""onesidegen.py <row.json> <out_dir>: `no fan-in-two AND/OR circuit of at most k gates represents this a-by-b graph on
the one-a-side promise`, for k below the number of essential vertices on a graph with an induced path on four vertices.
Instant: the generic lemma (sol/templates/oneside_p4.lean, from s66lem's public proof) plus the instance data.
Prints `OK <path> k=0`, or SKIP when the argument does not reach the instance."""
import itertools, json, os, re, sys

STMT = re.compile(r"¬ \(PEqualNP\.Represents\.RepSizeAtMost \(fun \(u : Fin (\d+)\) \(v : Fin (\d+)\) => "
                  r"\((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\) (\d+)\)")


def finset(xs, size):
    if len(xs) == size:
        return f"(Finset.univ : Finset (Fin {size}))"
    return "({" + ", ".join(map(str, xs)) + "}" + f" : Finset (Fin {size}))"


def main():
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        uid = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next(g for g in row["gaps"] if uid is None or g["id"] == uid[1])
    st = " ".join(row["statement"].split())
    m = STMT.fullmatch(st)
    if not m:
        sys.exit("SKIP: another shape")
    a, b, mask, stride, k = map(int, m.groups())
    A = [[bool(mask >> (stride * u + v) & 1) for v in range(b)] for u in range(a)]
    rows, cols = range(a), range(b)
    er = [u for u in rows if any(A[u][v] and not all(A[x][v] for x in rows) for v in cols)]
    ec = [v for v in cols if any(A[u][v] and not all(A[u]) for u in rows)]
    if len(er) + len(ec) < k + 1:
        sys.exit(f"SKIP: k={k} is not below the {len(er) + len(ec)} essential vertices")
    p4 = next(((u0, u1, v0, v1) for u0, u1, v0, v1 in itertools.product(rows, rows, cols, cols)
               if A[u0][v0] and A[u1][v0] and A[u0][v1] and not A[u1][v1]
               and not all(A[u0]) and not all(A[u1])
               and not all(A[x][v0] for x in rows) and not all(A[x][v1] for x in rows)), None)
    if p4 is None:
        sys.exit("SKIP: no induced path")
    uid = row["id"].replace("-", "_")
    here = os.path.dirname(os.path.abspath(__file__))
    head = open(os.path.join(here, "oneside_p4.lean")).read().replace("__UID__", uid)
    graph = f"(fun (u : Fin {a}) (v : Fin {b}) => ({mask} : ℕ).testBit ({stride} * u.val + v.val))"
    tail = f"""
theorem PEqualNP.Outside.{uid} :
    {st} := by
  exact PEqualNP.Outside.{uid}_aux.not_RepSizeAtMost_of_ess_and_P4
    {graph}
    {finset(er, a)} {finset(ec, b)} (by decide) (by decide) (by decide)
    {" ".join(map(str, p4))} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
"""
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, uid + ".lean")
    open(path, "w").write(head + tail)
    print(f"OK {path} k=0")


main()
