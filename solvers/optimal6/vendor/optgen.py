#!/usr/bin/env python3
"""optgen.py <row.json> <out_dir>: exact witness for the pequalnp `optimal6` family.

    ∃ C, FanInTwo C ∧ ReadsBack 6 C ∧ C.size = N [∧ C.depth 6 ≤ D] [∧ notCount C ≤ K]
        ∧ ∀ x, C.eval (ofFn x) = T.testBit (tableIndex x)

Synthesis is exact (`opt6sat.solve_sat`, a CNF that is sound and complete for the Lean
statement); `ra/cgp6_fast` is only a fast path in front of it. Every witness is re-evaluated
on all 64 assignments and re-checked against Lean's size / fan-in / reads-back / depth /
NOT-count definitions before a file is written, so this generator never writes a proof it
has not understood.

Prints `OK <path> k=0`; exit 2 = statement shape not handled; exit 3 = no circuit.
On UNSAT it says so, and with OPT_RELAX_T > 0 it also probes the one-step relaxation
(`C.depth 6 ≤ D+1`, or `notCount C ≤ K+1`) so the log records whether the row's bound is
merely one too tight.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import opt6sat as S


def row_of(raw):
    if isinstance(raw.get("gaps"), list) and raw["gaps"]:
        return raw["gaps"][0]
    return raw.get("gap") or raw


def lean_imports(g):
    return g.get("imports") or ["PEqualNP.Defs"]


def render(g, gates, out):
    mod = g["module"]
    name = mod.rsplit(".", 1)[-1]
    stmt = g["statement"].strip()
    nconj = S.parse_statement(stmt)[4]
    wit = ", ".join("⟨.%s, [%s]⟩" % (op, ", ".join(map(str, ins))) for op, ins in gates)
    body = "\n".join("  " + line.strip() for line in stmt.splitlines()).strip()
    imports = "".join("import %s\n" % i for i in lean_imports(g))
    tail = ", ".join(["by decide +kernel"] * (nconj - 2))
    return imports + """
namespace %(mod)s
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[%(wit)s], %(out)d⟩
end %(mod)s

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem %(mod)s : %(body)s :=
  ⟨%(mod)s.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, %(mod)s.witness],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
       intro j hj
       change j < %(n)d at hj
       interval_cases j <;> decide,
    %(tail)s⟩
""" % dict(mod=mod, wit=wit, out=out, body=body, n=len(gates), tail=tail)


def main(argv):
    if len(argv) < 3:
        print("usage: optgen.py <row.json> <out_dir>", file=sys.stderr)
        return 2
    raw = json.load(open(argv[1]))
    out_dir = argv[2]
    g = row_of(raw)
    parsed = S.parse_statement(g.get("statement") or "")
    if not parsed:
        print("SKIP: statement shape not handled")
        return 2
    N, T, D, K, _ = parsed
    solver = os.environ.get("OPT_SOLVER", "cadical")
    cgp_t = float(os.environ.get("OPT_CGP_T", "2"))
    sat_t = float(os.environ.get("OPT_T", "120"))
    relax_t = float(os.environ.get("OPT_RELAX_T", "0"))

    gates = None
    cgp = S.cgp(N, T, D, K, cgp_t)
    if cgp:
        gates, out = cgp
    else:
        res = S.solve_sat(N, T, D, K, sat_t, solver)
        if isinstance(res, str) or res is None:
            bound = (" depth<=%d" % D if D is not None else "") + (" notCount<=%d" % K if K is not None else "")
            if res == "UNSAT":
                print("UNSAT: no circuit with %d gates%s (exact CNF, %s)" % (N, bound, solver))
            else:
                print("UNKNOWN: no circuit with %d gates%s found in %ds (exact CNF, %s); not a proof"
                      % (N, bound, int(sat_t), solver))
            if relax_t > 0 and res == "UNSAT":
                if D is not None:
                    rr = S.solve_sat(N, T, D + 1, K, relax_t, solver)
                    print("RELAX depth<=%d -> %s" % (D + 1, rr if isinstance(rr, str) or rr is None else "SAT"))
                if K is not None:
                    rr = S.solve_sat(N, T, D, K + 1, relax_t, solver)
                    print("RELAX notCount<=%d -> %s" % (K + 1, rr if isinstance(rr, str) or rr is None else "SAT"))
            return 3
        gates, out = res

    err = S.check(gates, out, T, N, D, K)
    if err:
        print("INTERNAL: witness failed the re-check (%s); refusing to write" % err)
        return 3
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, g["module"].rsplit(".", 1)[-1] + ".lean")
    with open(path, "w") as h:
        h.write(render(g, gates, out))
    print("OK %s k=0" % path)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
