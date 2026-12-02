#!/usr/bin/env python3
"""covergen.py <row.json> <out_dir>: "Six-bit table with low word L and high word H has an exact cover by at most K
axis-aligned subcubes" (pequalnp family). Prime implicants of the 64-bit table + exact minimum cover (branch and bound),
re-verified here, emitted as the rival shape (witness Finset, `decide +kernel`). Prints `OK <path> k=0`."""
import itertools, json, os, re, sys

HEAD = re.compile(r"Nat\.testBit \(\((\d+) : Nat\) \+ \((\d+) : Nat\) \* 4294967296\).*?cover\.card ≤ (\d+)|"
                  r"cover\.card ≤ (\d+).*?Nat\.testBit \(\((\d+) : Nat\) \+ \((\d+) : Nat\) \* 4294967296\)", re.S)


def pts(c):  # cube c in {0,1,2}^6 -> bitmask over the 64 codes
    m = 0
    for x in range(64):
        if all(c[i] == 2 or c[i] == (x >> i) & 1 for i in range(6)):
            m |= 1 << x
    return m


def min_cover(T, K):
    cubes = [(c, pts(c)) for c in itertools.product((0, 1, 2), repeat=6)]
    impl = [(c, m) for c, m in cubes if m and m & ~T == 0]
    primes = [(c, m) for c, m in impl if not any(m2 != m and m2 & m == m for _, m2 in impl)]
    best = [None]

    def go(left, chosen):
        if left == 0:
            if best[0] is None or len(chosen) < len(best[0]):
                best[0] = list(chosen)
            return
        lim = (len(best[0]) - 1) if best[0] else K
        if len(chosen) >= lim:
            return
        # lower bound: disjoint minterms that no single prime covers together
        lb, rem = 0, left
        while rem:
            x = rem & -rem
            u = 0
            for _, m in primes:
                if m & x:
                    u |= m
            rem &= ~u
            lb += 1
        if len(chosen) + lb > lim:
            return
        # branch on the minterm with fewest covering primes
        bx, bc = None, None
        r = left
        while r:
            x = r & -r
            r ^= x
            cs = [p for p in primes if p[1] & x]
            if bc is None or len(cs) < len(bc):
                bx, bc = x, cs
                if len(cs) == 1:
                    break
        for c, m in sorted(bc, key=lambda p: -bin(p[1] & left).count("1")):
            chosen.append(c)
            go(left & ~m, chosen)
            chosen.pop()

    go(T, [])
    return best[0]


def main():
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        uid = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next(g for g in row["gaps"] if uid is None or g["id"] == uid[1])
    st = row["statement"].strip()
    if st.startswith("¬"):
        sys.exit("SKIP: refute side")
    m = HEAD.search(st)
    if not m:
        sys.exit("SKIP: statement shape")
    lo, hi, K = (m[1], m[2], m[3]) if m[1] else (m[5], m[6], m[4])
    lo, hi, K = int(lo), int(hi), int(K)
    W = lo + hi * 4294967296
    T = W & ((1 << 64) - 1)
    cov = min_cover(T, K)
    if cov is None:
        sys.exit(f"SKIP: no cover with <= {K} cubes")
    u = 0
    for c in cov:
        u |= pts(c)
    assert u == T and len(set(cov)) == len(cov) <= K
    name = row.get("module") or ("PEqualNP.Outside." + row["id"].replace("-", "_"))
    wit = ", ".join("![" + ", ".join(map(str, c)) + "]" for c in cov)
    imports = "\n".join(f"import {i}" for i in row.get("imports", ["PEqualNP.Defs"]))
    src = f"""{imports}

theorem {name} : ({st}) := by
  dsimp only
  refine ⟨{{{wit}}}, by decide, ?_⟩
  decide +kernel
"""
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, os.path.basename(row.get("file") or (row["id"].replace("-", "_") + ".lean")))
    open(path, "w").write(src)
    print(f"OK {path} k=0 cubes={len(cov)}/{K}")


if __name__ == "__main__":
    main()
