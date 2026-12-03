#!/usr/bin/env python3
"""side5gen.py <row.json> <out_dir>: the "Side-five table T" wave (2026-12-03, rival waves a5562d212d / 36c193ab4e).

prove : ∃ C, FanInTwo C ∧ ReadsBack 10 C ∧ C.size ≤ N ∧ Represents (fun i j : Fin 5 => testBit T (5i+j)) C
refute: ¬ (that ∃)   ->   proved false by the same witness: ¬ ¬ ∃ ..., `intro h; apply h`.
The witness is the exact minimum circuit from sol/ra/minc (the onerow engine: same 10 one-hot inputs, rows 0..4 and
columns 5..9), re-evaluated here before emitting. Tactics are the ones in merged rival proofs of this wave.
Prints `OK <path> k=0`; exits non-zero when the minimum exceeds N (then a prove unit is false and a refute unit is true).
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
TB = re.compile(r"C\.size ≤ (\d+) ∧\s*PEqualNP\.Represents\.Represents \(fun \(i : Fin 5\) \(j : Fin 5\) => "
                r"Nat\.testBit (\d+) \(5 \* i\.val \+ j\.val\)\) C")


def main() -> int:
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        uid = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))[1]
        row = next(g for g in row["gaps"] if g["id"] == uid)
    st = " ".join(row["statement"].split())
    refute = st.startswith("¬")
    m = TB.search(st)
    if not m or "ReadsBack 10 C" not in st or not ("∃ C" in st):
        print("SKIP: not a Side-five 5x5 statement", file=sys.stderr); return 2
    bound, T = int(m[1]), int(m[2])
    r = subprocess.run([os.path.join(HERE, "ra", "minc"), str(T), os.environ.get("MINC_T", "60")],
                       capture_output=True, text=True, timeout=int(os.environ.get("MINC_T", "60")) + 10)
    mm = re.search(r"^k (\d+)\n((?:(?:and|or|not) -?\d+ -?\d+\n?)+)", r.stdout, re.M)
    if not mm:
        print("FAIL minc", r.stdout[-200:], file=sys.stderr); return 3
    k = int(mm[1]); gates = [l.split() for l in mm[2].split("\n") if l]
    if k > bound:
        print(f"FAIL minimum {k} > bound {bound}: {'claim is true, no refutation' if refute else 'statement is false'}",
              file=sys.stderr); return 4
    # re-evaluate the witness on all 25 one-hot points before emitting
    pts = [(a, b) for a in range(5) for b in range(5)]
    vals = [sum(1 << p for p, (a, b) in enumerate(pts) if (a == i if i < 5 else b == i - 5)) for i in range(10)]
    for o, a, b in gates:
        x = vals[int(a)]
        vals.append((x & vals[int(b)]) if o == "and" else (x | vals[int(b)]) if o == "or" else (~x & (2**25 - 1)))
    assert vals[-1] == T and len(gates) == k, "witness does not compute the table"
    wit = "⟨[" + ", ".join(f"⟨.{o}, [{a}{', ' + b if o != 'not' else ''}]⟩" for o, a, b in gates) + f"], {10 + k - 1}⟩"
    name = row["module"]
    body = (f"  refine ⟨{wit}, ?_, ?_, ?_, ?_⟩\n"
            "  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq\n"
            "    unfold PEqualNP.MetaComplexity.FanInTwo\n"
            "    decide\n"
            "  · decide\n"
            "  · decide\n"
            "  · decide +kernel\n")
    stmt = row["statement"].strip()
    if refute:
        lean = f"{chr(10).join('import ' + i for i in row['imports'])}\n\ntheorem {name} : ¬ ({stmt}) := by\n  intro h\n  apply h\n{body}"
    else:
        lean = f"{chr(10).join('import ' + i for i in row['imports'])}\n\ntheorem {name} : {stmt} := by\n{body}"
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, os.path.basename(row["file"]))
    open(path, "w").write(lean)
    print(f"OK {path} k=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
