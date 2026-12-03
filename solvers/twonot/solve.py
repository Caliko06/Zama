#!/usr/bin/env python3
"""twonotgen.py <row.json> <out_dir>: "Six-input table T requires at least two NOT gates" (wave 3a92d52eaf).

Markov: a fan-in-two circuit with at most one NOT has at most one 1->0 descent along any chain x0 <= x1 <= x2 <= x3.
So a chain with values 1,0,1,0 forces two NOTs. Proof shape: grayboywilliams' merged L_meta_135377 (PR #155759),
templates/twonot_ref.lean, whose two_not_floor lemma takes the chain; only T, the four points and the names change.
Prints `OK <path> k=0`; exit 2 = statement shape not handled, 3 = no 1,0,1,0 chain (statement false: never fakes).
"""
import json, os, re, sys
REF = os.path.join(os.path.dirname(os.path.abspath(__file__)), "templates", "twonot_ref.lean")
REF_T, REF_PTS, REF_NAME = "71209856245217328", (5, 7, 31, 63), "L_meta_135377"

def chain(T):
    f = lambda m: (T >> m) & 1
    sup = lambda m: [s for s in range(64) if s & m == m and s != m]
    for a in range(64):
        if f(a) != 1: continue
        for b in sup(a):
            if f(b) != 0: continue
            for c in sup(b):
                if f(c) != 1: continue
                for d in sup(c):
                    if f(d) == 0: return a, b, c, d
    return None

def main():
    row = json.load(open(sys.argv[1])); g = (row.get("gaps") or [None])[0] or row.get("gap") or row; out = sys.argv[2]
    st = " ".join(g["statement"].split())
    m = re.fullmatch(r"∀ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C → \(∀ x : Fin 6 → Bool, "
                     r"C\.eval \(List\.ofFn x\) = \((\d+) : Nat\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) → "
                     r"2 ≤ PEqualNP\.NotBracket\.notCount C", st)
    if not m: print("SKIP: statement shape not handled"); sys.exit(2)
    T = int(m.group(1)); pts = chain(T)
    if not pts: print("FAIL no 1,0,1,0 chain: at most one NOT suffices"); sys.exit(3)
    name = g["module"].rsplit(".", 1)[-1]
    src = open(REF).read()
    i = src.index(f"theorem PEqualNP.Outside.{REF_NAME} :")
    head, tail = src[:i], src[i:]
    for old, new in zip(REF_PTS, pts): tail = tail.replace(f"Nat.testBit {old} j.val", f"Nat.testBit {new} j.@@")
    tail = tail.replace("j.@@", "j.val").replace(REF_T, str(T))
    src = (head + tail).replace(REF_NAME, name)
    assert str(T) in src and REF_NAME not in src
    os.makedirs(out, exist_ok=True); path = os.path.join(out, f"{name}.lean"); open(path, "w").write(src)
    print(f"OK {path} k=0")

if __name__ == "__main__": main()
