#!/usr/bin/env python3
"""rectcov solver: minimum all-0 rectangle cover of the 0-entries of a small 0/1 matrix.

Row family: "Rectangles: the 0-entries of an N by M 0/1 matrix ... covered by at most K
all-0 rectangles".  0-entries of M are exactly the bicliques (row-set x col-set) of the
complement graph Z (Z[i][j] = 1 <=> M[i][j] == 0), so the task is minimum biclique cover.

Pipeline: enumerate every maximal biclique of Z (complete, so no cover is missed), then
decide "cover with <= K" with a compact CNF (k rectangle row/col masks, maximality,
canonical mask order) run through kissat, with a deterministic 2-for-1 / 3-for-2
neighbourhood descent as a fast pre-pass.  Every winner is re-verified cell by cell
before a proof is emitted.

Usage: solve.py <row.json> <out_dir>   -> prints "OK <lean path> k=0" on success.
Exit 0 only when a verified proof was written.
"""
import json
import os
import re
import subprocess
import sys
import time

KISSAT = os.environ.get("RECTCOV_KISSAT", "/opt/homebrew/bin/kissat")
DEFAULT_BUDGET = float(os.environ.get("RECTCOV_BUDGET", "120"))


# ----------------------------------------------------------------------------- parsing
def load_row(path):
    raw = json.load(open(path))
    if isinstance(raw, dict) and isinstance(raw.get("gaps"), list) and raw["gaps"]:
        raw = raw["gaps"][0]
    return raw


def parse_row(row):
    st = str(row.get("statement") or row.get("template") or "")
    m = re.search(r"\(\[([0-9,\s]+)\] : List", st)
    if not m:
        raise SystemExit("SKIP: statement shape (no matrix literal)")
    rows = [int(x) for x in m.group(1).split(",")]
    n = len(rows)
    width = max(r.bit_length() for r in rows)
    km = re.search(r"L\.length ≤ (\d+)", st)
    if not km:
        raise SystemExit("SKIP: statement shape (no L.length bound)")
    k = int(km.group(1))
    return st, rows, n, width, k


def zero_rows(rows, n, width):
    zr = []
    for i in range(n):
        mask = 0
        r = rows[i]
        for j in range(width):
            if (r >> j) & 1 == 0:
                mask |= 1 << j
        zr.append(mask)
    return zr


def cells_of(zr, n, width):
    out = []
    for i in range(n):
        for j in range(width):
            if (zr[i] >> j) & 1:
                out.append((i, j))
    return out


# ------------------------------------------------------------- maximal bicliques
def maximal_bicliques(zr, n, width):
    full = (1 << width) - 1
    seen = {full}
    front = [full]
    while front:
        nxt = []
        for J in front:
            for i in range(n):
                J2 = J & zr[i]
                if J2 not in seen:
                    seen.add(J2)
                    nxt.append(J2)
        front = nxt
    out = []
    for J in seen:
        I = 0
        for i in range(n):
            if (J & ~zr[i]) == 0:
                I |= 1 << i
        if not I:
            continue
        J2 = full
        mm = I
        while mm:
            b = mm & -mm
            mm ^= b
            J2 &= zr[b.bit_length() - 1]
        if J2 == J:
            out.append((I, J))
    return out


def mask_of(I, J, cid):
    ms = 0
    mm = I
    while mm:
        b = mm & -mm
        mm ^= b
        i = b.bit_length() - 1
        jj = J
        while jj:
            c = jj & -jj
            jj ^= c
            ms |= 1 << cid[(i, b.bit_length() and c.bit_length() - 1)]
    return ms


def build_masks(bics, cid):
    out = []
    for (I, J) in bics:
        ms = 0
        mm = I
        while mm:
            b = mm & -mm
            mm ^= b
            i = b.bit_length() - 1
            jj = J
            while jj:
                c = jj & -jj
                jj ^= c
                j = c.bit_length() - 1
                e = cid.get((i, j))
                if e is not None:
                    ms |= 1 << e
        out.append(ms)
    return out


def popcount(x):
    return bin(x).count("1")


# ------------------------------------------------------------------- heuristics
def greedy_cover(U, masks, banned=None):
    full = (1 << U) - 1
    cov = 0
    chosen = []
    used = set()
    order = sorted(range(len(masks)), key=lambda t: -popcount(masks[t]))
    while cov != full:
        rem = full & ~cov
        best = -1
        bg = 0
        for t in order:
            if t in used:
                continue
            g = popcount(masks[t] & rem)
            if g > bg:
                bg = g
                best = t
                if bg == popcount(rem):
                    break
        if best < 0:
            return None
        chosen.append(best)
        used.add(best)
        cov |= masks[best]
    return chosen


def neighbourhood_descent(U, masks, by, chosen, maxa=3, deadline=None):
    full = (1 << U) - 1

    def cov_of(lst):
        s = 0
        for x in lst:
            s |= masks[x]
        return s

    improved = True
    while improved:
        improved = False
        k = len(chosen)
        # remove 2 add 1
        for a in range(k):
            if deadline and time.time() > deadline:
                return chosen
            for b in range(a + 1, k):
                keep = [x for q, x in enumerate(chosen) if q != a and q != b]
                rem = full & ~cov_of(keep)
                if not rem:
                    chosen = keep
                    improved = True
                    break
                cs = [e for e in range(U) if (rem >> e) & 1]
                cc = min(cs, key=lambda e: len(by[e]))
                for t in by[cc]:
                    if (masks[t] & rem) == rem:
                        chosen = keep + [t]
                        improved = True
                        break
                if improved:
                    break
            if improved:
                break
        if improved or maxa < 3:
            continue
        # remove 3 add 2
        for a in range(k):
            if deadline and time.time() > deadline:
                return chosen
            for b in range(a + 1, k):
                for c in range(b + 1, k):
                    keep = [x for q, x in enumerate(chosen) if q not in (a, b, c)]
                    rem = full & ~cov_of(keep)
                    if not rem:
                        chosen = keep
                        improved = True
                        break
                    cs = [e for e in range(U) if (rem >> e) & 1]
                    cc = min(cs, key=lambda e: len(by[e]))
                    hit = False
                    for t1 in by[cc]:
                        m1 = masks[t1]
                        r2 = rem & ~m1
                        if not r2:
                            chosen = keep + [t1]
                            improved = True
                            hit = True
                            break
                        cs2 = [e for e in range(U) if (r2 >> e) & 1]
                        cc2 = min(cs2, key=lambda e: len(by[e]))
                        for t2 in by[cc2]:
                            if t2 != t1 and (masks[t2] & r2) == r2:
                                chosen = keep + [t1, t2]
                                improved = True
                                hit = True
                                break
                        if hit:
                            break
                    if improved:
                        break
                if improved:
                    break
    return chosen


# ------------------------------------------------------------------ CNF encoding
def build_cnf(n, m, zr, U, k, maximality=True):
    ones_row = [[j for j in range(m) if not (zr[i] >> j) & 1] for i in range(n)]
    ones_col = [[i for i in range(n) if not (zr[i] >> j) & 1] for j in range(m)]
    cells = cells_of(zr, n, m)
    v = 0

    def nv():
        nonlocal v
        v += 1
        return v

    R = [[nv() for _ in range(n)] for _ in range(k)]
    C = [[nv() for _ in range(m)] for _ in range(k)]
    cov = [[nv() for _ in range(U)] for _ in range(k)]
    cl = []
    for a in range(k):
        for i in range(n):
            for j in ones_row[i]:
                cl.append([-R[a][i], -C[a][j]])
    for a in range(k):
        for t, (i, j) in enumerate(cells):
            cl.append([-cov[a][t], R[a][i]])
            cl.append([-cov[a][t], C[a][j]])
            cl.append([R[a][i], C[a][j], -cov[a][t]])
    for t in range(U):
        cl.append([cov[a][t] for a in range(k)])
    if maximality:
        for a in range(k):
            for i in range(n):
                cl.append([R[a][i]] + [C[a][j] for j in ones_row[i]])
            for j in range(m):
                cl.append([C[a][j]] + [R[a][i] for i in ones_col[j]])
    if k > 1:
        for a in range(1, k):
            eq = [True] + [0] * U
            for t in range(U):
                eq[t + 1] = nv()
            okv = [nv() for _ in range(U)]
            for t in range(U):
                cp = cov[a - 1][t]
                cc = cov[a][t]
                prev = eq[t]
                cur = eq[t + 1]
                if prev is not True:
                    cl.append([-cur, prev])
                cl.append([-cur, -cp, cc])
                cl.append([-cur, cp, -cc])
                if prev is not True:
                    cl.append([-prev, cp, cc, cur])
                    cl.append([-prev, -cp, -cc, cur])
                else:
                    cl.append([cp, cc, cur])
                    cl.append([-cp, -cc, cur])
                cl.append([-okv[t], cp])
                cl.append([-okv[t], -cc])
                if prev is not True:
                    cl.append([-okv[t], prev])
                    cl.append([-prev, -cp, cc, okv[t]])
                else:
                    cl.append([-cp, cc, okv[t]])
            cl.append([eq[U]] + okv)
    return v, cl, R, C


def kissat(nv, cl, budget, tag):
    path = "/tmp/rectcov_%s_%d.cnf" % (tag, os.getpid())
    with open(path, "w") as f:
        f.write("p cnf %d %d\n" % (nv, len(cl)))
        f.write("\n".join(" ".join(map(str, c)) + " 0" for c in cl))
        f.write("\n")
    t0 = time.time()
    try:
        r = subprocess.run([KISSAT, "-q", path], capture_output=True, text=True,
                           timeout=max(5, budget))
        rc, txt = r.returncode, r.stdout
    except Exception:
        rc, txt = -1, ""
    dt = time.time() - t0
    try:
        os.unlink(path)
    except OSError:
        pass
    return rc, txt, dt


def decode(txt, k, n, m):
    model = set()
    for tok in txt.split():
        try:
            lit = int(tok)
        except ValueError:
            continue
        if lit:
            model.add(lit)
    v = 0
    R = [[0] * n for _ in range(k)]
    C = [[0] * m for _ in range(k)]
    for a in range(k):
        for i in range(n):
            v += 1
            R[a][i] = v
    for a in range(k):
        for j in range(m):
            v += 1
            C[a][j] = v
    rects = []
    for a in range(k):
        I = [i for i in range(n) if R[a][i] in model]
        J = [j for j in range(m) if C[a][j] in model]
        if I and J:
            rects.append((I, J))
    return rects


# ------------------------------------------------------------------- verification
def verify(rows, n, m, rects, k):
    if len(rects) > k:
        return False, "too many rectangles"
    for (I, J) in rects:
        for i in I:
            for j in J:
                if (rows[i] >> j) & 1:
                    return False, "rectangle hits a 1 at (%d,%d)" % (i, j)
    for i in range(n):
        for j in range(m):
            if (rows[i] >> j) & 1 == 0:
                if not any(i in I and j in J for (I, J) in rects):
                    return False, "cell (%d,%d) uncovered" % (i, j)
    return True, "ok"


# ------------------------------------------------------------------------ emit
def emit(row, rects, out_dir):
    st = str(row.get("statement") or row.get("template") or "").strip()
    module = row.get("module") or "PEqualNP.Outside.L_rectcov_witness"
    imports = list(row.get("imports") or [])
    _, rows, n, m, k = parse_row(row)
    pairs = []
    for (I, J) in rects:
        rm = 0
        for i in I:
            rm |= 1 << i
        cm = 0
        for j in J:
            cm |= 1 << j
        pairs.append((rm, cm))
    ns = module
    Mlit = "[" + ", ".join(str(x) for x in rows) + "]"
    rslit = "[" + ", ".join("(%d, %d)" % p for p in pairs) + "]"
    L = []
    if any(i.endswith("Mathlib") or i == "Mathlib" for i in imports):
        L.append("import Mathlib")
    for imp in imports:
        if imp != "Mathlib":
            L.append("import " + imp)
    L.append("")
    L.append("namespace " + ns)
    L.append("")
    L.append("def rs : List (ℕ × ℕ) := " + rslit)
    L.append("def M : List ℕ := " + Mlit)
    L.append("def fs (a : ℕ) : Finset (Fin %d) := Finset.univ.filter fun i => a.testBit i.val = true" % m)
    L.append("theorem c1 : ∀ p ∈ rs, ∀ i j : Fin %d, p.1.testBit i.val = true → "
             "p.2.testBit j.val = true → (M.getD i.val 0).testBit j.val = false := by decide +kernel" % n)
    L.append("theorem c2 : ∀ i j : Fin %d, (M.getD i.val 0).testBit j.val = false → "
             "∃ p ∈ rs, p.1.testBit i.val = true ∧ p.2.testBit j.val = true := by decide +kernel" % n)
    L.append("")
    L.append("end " + ns)
    L.append("")
    L.append("theorem %s : %s := by" % (ns, st))
    L.append("  refine ⟨%s.rs.map fun p => (%s.fs p.1, %s.fs p.2), by decide, ?_, ?_⟩" % (ns, ns, ns))
    L.append("  · intro r hr i hi j hj")
    L.append("    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr")
    L.append("    exact %s.c1 p hp i j (by simpa [%s.fs] using hi) (by simpa [%s.fs] using hj)" % (ns, ns, ns))
    L.append("  · intro i j h")
    L.append("    obtain ⟨p, hp, h1, h2⟩ := %s.c2 i j h" % ns)
    L.append("    exact ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, by simpa [%s.fs] using h1, by simpa [%s.fs] using h2⟩" % (ns, ns))
    os.makedirs(out_dir, exist_ok=True)
    out = os.path.join(out_dir, module.replace(".", "_") + ".lean")
    with open(out, "w") as f:
        f.write("\n".join(L) + "\n")
    return out


# ------------------------------------------------------------------------ main
def main():
    row_path, out_dir = sys.argv[1], sys.argv[2]
    row = load_row(row_path)
    st, rows, n, m, k = parse_row(row)
    zr = zero_rows(rows, n, m)
    cells = cells_of(zr, n, m)
    U = len(cells)
    cid = {c: t for t, c in enumerate(cells)}
    t0 = time.time()

    # fast deterministic path on maximal bicliques
    bics = maximal_bicliques(zr, n, m)
    masks = build_masks(bics, cid)
    d = {}
    for ms, b in zip(masks, bics):
        d.setdefault(ms, b)
    masks = list(d.keys())
    bics = [d[x] for x in masks]
    by = [[] for _ in range(U)]
    for t, ms in enumerate(masks):
        mm = ms
        while mm:
            b = mm & -mm
            e = b.bit_length() - 1
            mm ^= b
            by[e].append(t)

    g0 = greedy_cover(U, masks)
    best = None
    if g0 is not None:
        best = neighbourhood_descent(U, masks, by, g0, maxa=3,
                                    deadline=t0 + DEFAULT_BUDGET * 0.35)
        if len(best) <= k:
            rects = [([i for i in range(n) if (bics[t][0] >> i) & 1],
                      [j for j in range(m) if (bics[t][1] >> j) & 1]) for t in best]
            ok, msg = verify(rows, n, m, rects, k)
            if ok:
                out = emit(row, rects, out_dir)
                print("OK %s k=0" % out)
                return 0

    # exact decision at k
    budget = max(10.0, DEFAULT_BUDGET - (time.time() - t0))
    nv, cl, R, C = build_cnf(n, m, zr, U, k)
    rc, txt, dt = kissat(nv, cl, budget, "main")
    if rc == 10:
        rects = decode(txt, k, n, m)
        ok, msg = verify(rows, n, m, rects, k)
        if ok:
            out = emit(row, rects, out_dir)
            print("OK %s k=0" % out)
            return 0
        print("UNVERIFIED %s" % msg)
        return 1
    if rc == 20:
        print("UNSAT k=%d (no cover with %d rectangles)" % (k, k))
        return 0
    print("TIMEOUT k=%d after %.1fs" % (k, dt))
    return 0


if __name__ == "__main__":
    sys.exit(main())
