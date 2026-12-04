#!/usr/bin/env python3
"""solve.py <row.json> <out_dir>: wave 02a49509f4, "Six-input truth table T has an AND/OR/NOT circuit with at most K gates".

statement: HasCircuitSize 6 (fun x => (T : ℕ).testBit (tableIndex x)) K
Witness: the circuit in row["sketch"] when present (re-evaluated here on all 64 inputs), else sol/ra/cgp6_fast.
Proof: ReplayCol.hasCircuitSize_of_colReplay C (by decide +kernel), the form of merged rival proofs.
Input i is the column whose bit r is bit i of r (= tableIndex convention). Prints `OK <path>`;
exits non-zero when no circuit of size <= K is found (never fakes a proof).
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
CGP = os.path.join(HERE, "vendor", "ra", "cgp6_fast")
ST = re.compile(r"^\(?PEqualNP\.MetaComplexity\.HasCircuitSize 6 \(fun x : Fin 6 → Bool => \((\d+) : ℕ\)\.testBit "
                r"\(PEqualNP\.MetaComplexity\.tableIndex x\)\) (\d+)\)?$")
M = (1 << 64) - 1
IN = [sum(1 << r for r in range(64) if (r >> i) & 1) for i in range(6)]


def evaluate(gates):
    v = list(IN)
    for o, a, b in gates:
        if o == "not":
            v.append(~v[a] & M)
        else:
            v.append(v[a] & v[b] if o == "and" else v[a] | v[b])
    return v[-1]


def from_sketch(sk):
    g = [(o.lower(), int(a), int(b or -1)) for o, a, b in re.findall(r"\b(AND|OR|NOT)\((\d+)(?:,\s*(\d+))?\)", sk or "")]
    return g or None


def from_cgp(T, K):
    budget = float(os.environ.get("SIX6UB_T", "20"))
    for seed in (1, 7, 42, 1234):
        try:
            r = subprocess.run([CGP, str(T), str(K), f"{budget / 4:.1f}", os.environ.get("SIX6UB_THREADS", "4"), str(seed)],
                               capture_output=True, text=True, timeout=budget / 4 + 10)
        except subprocess.TimeoutExpired:
            continue
        if r.returncode == 0 and r.stdout.strip():
            t = [int(x) for x in r.stdout.split()]
            return [(("and", "or", "not")[t[1 + 3 * i]], t[2 + 3 * i], t[3 + 3 * i]) for i in range(t[0])]
    return None


def main() -> int:
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        m = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next((g for g in row["gaps"] if m and g["id"] == m[1]), row["gaps"][0])
    m = ST.match(" ".join(row["statement"].split()))
    if not m:
        print("SKIP: not a six-input HasCircuitSize upper-bound statement", file=sys.stderr); return 2
    T, K = int(m[1]), int(m[2])
    gates, src = None, ""
    g = from_sketch(row.get("sketch"))
    if g and len(g) <= K and evaluate(g) == T:
        gates, src = g, "sketch"
    else:
        g = from_cgp(T, K)
        if g and len(g) <= K and evaluate(g) == T:
            gates, src = g, "cgp6_fast"
    if gates is None:
        print(f"FAIL no circuit of size <= {K} found for T={T}", file=sys.stderr); return 3
    wit = "⟨[" + ", ".join(f"⟨.{o}, [{a}{', ' + str(b) if o != 'not' else ''}]⟩" for o, a, b in gates) + f"], {5 + len(gates)}⟩"
    lean = ("\n".join("import " + i for i in row["imports"]) + "\n\n"
            f"theorem {row['module']} : {row['statement'].strip()} := by\n"
            "  exact PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay\n"
            f"    {wit}\n"
            "    (by decide +kernel)\n")
    os.makedirs(out, exist_ok=True)
    path = os.path.abspath(os.path.join(out, os.path.basename(row["file"])))
    open(path, "w").write(lean)
    print(f"source {src} size {len(gates)} <= {K}", file=sys.stderr)
    print(f"OK {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
