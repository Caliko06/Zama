#!/usr/bin/env python3
"""solve.py <row.json> <out_dir>:
"Find a circuit of at most N gates for six-input table T" (wave ff3125fd8c).
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 -> Bool => (T : Nat).testBit (tableIndex x)) N.
Fast path: ra/cgp6_fast (multi-threaded C++ 64-bit CGP).
Exact path: optgen_sat.solve (Kissat exact synthesis).
Independent 64-input verification before emitting Lean. Never fakes.
"""
import json, os, re, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "vendor"))
os.environ["PATH"] = "/opt/homebrew/bin:/usr/local/bin:" + os.environ.get("PATH", "")
import optgen_sat  # noqa: E402


def main() -> int:
    raw = json.load(open(sys.argv[1]))
    row = (raw.get("gaps") or [None])[0] or raw.get("gap") or raw
    out = sys.argv[2]
    st = row["statement"].strip()
    flat = " ".join(st.split())
    m = re.search(
        r"^PEqualNP\.MetaComplexity\.HasCircuitSize 6 "
        r"\(fun x : Fin 6 → Bool => \((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) (\d+)$",
        flat,
    )
    if not m:
        print("SKIP: not HasCircuitSize 6 statement", file=sys.stderr)
        return 2
    T, N = int(m.group(1)), int(m.group(2))
    t0 = time.time()
    cgp_t = float(os.environ.get("FINDC6_CGP_T", "2.5"))
    sat_t = float(os.environ.get("FINDC6_SAT_T", "8.0"))

    gates = optgen_sat.cgp(N, T, None, None, cgp_t)
    if not gates:
        gates = optgen_sat.solve(N, T, None, None, sat_t)
    if not gates or len(gates) > N or not optgen_sat.check(gates, T, None, None):
        print(f"FAIL no <= {N} gate 6-input circuit for T={T} in {time.time()-t0:.1f}s", file=sys.stderr)
        return 3
    for idx, (op, ins) in enumerate(gates):
        w = 6 + idx
        if any(i < 0 or i >= w for i in ins):
            print("FAIL invalid wire reference", file=sys.stderr)
            return 4

    out_w = 5 + len(gates)
    mod = row["module"]
    aux = mod + "_aux"
    imports = "\n".join("import " + i for i in (row.get("imports") or ["PEqualNP.Defs"]))
    wit = ", ".join(f"⟨.{op}, [{', '.join(map(str, ins))}]⟩" for op, ins in gates)
    wit = "⟨[" + wit + f"], {out_w}⟩"
    if "PEqualNP.Library.Helpers.ReplayCol" in (row.get("imports") or []):
        # ReplayCol form: statement-faithful, no FanInTwo unfolding, Lean ~5-11 s
        lean = (
            f"{imports}\n\n"
            f"theorem {mod} : {st} := by\n"
            f"  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay\n"
            f"    {wit}\n"
            f"    (by decide +kernel)\n"
        )
    else:
        lean = (
            f"{imports}\n\n"
            f"namespace {aux}\n\n"
            f"def witness : PEqualNP.CircuitLowerBounds.Circuit := {wit}\n\n"
            f"end {aux}\n\n"
            f"open {aux} in\n"
            f"set_option maxRecDepth 100000 in\n"
            f"set_option maxHeartbeats 0 in\n"
            f"theorem {mod} : {st} := by\n"
            f"  unfold PEqualNP.MetaComplexity.HasCircuitSize\n"
            f"  refine ⟨witness, ?_, ?_, ?_⟩\n"
            f"  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]\n"
            f"  · decide +kernel\n"
            f"  · decide +kernel\n"
        )
    os.makedirs(out, exist_ok=True)
    path = os.path.abspath(os.path.join(out, os.path.basename(row["file"])))
    open(path, "w").write(lean)
    print(f"OK {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
