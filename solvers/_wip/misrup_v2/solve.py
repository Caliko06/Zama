#!/usr/bin/env python3
"""misrup.py <row.json> <out_dir>: 'Eight-vertex ...: MIS partial function needs more than 3 monotone ANDs' (refute, size<=3 impossible)
via RUP-in-Lean (template sol/templates/misrup_ref.lean, L-meta-137781 generic checker verbatim).
Upgrades:
  1. Zero-SSH pure-Python exact rowCNF (0.001s vs ~15-25s remote Air `lake env lean` #eval).
  2. Intra-step backward implication-DAG hint trimming (drops unused unit-prop hints inside every RUP step).
  3. Liveness-based Trie Register Allocation + dead-input zeroing (`keys[i]=0`), shrinking clause IDs from ~180k (W=18) to ~300 (W=12..13) -> ~35-45% smaller proofs & faster Trie lookups!
  4. Parallel ThreadPoolExecutor CaDiCaL MUS + multi-seed LRAT portfolio.
Prints OK <path> k=0, exit 2 shape, 3 SAT/fail."""
import heapq, json, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))
REF = os.path.join(HERE, "templates", "misrup_ref.lean")
REF_N = "137781"


def mis_rows(E):
    adj = {(a, b) for a, b in E} | {(b, a) for a, b in E}
    out = []
    for s in range(256):
        I = [v for v in range(8) if s >> v & 1]
        if any((a, b) in adj for a in I for b in I):
            continue
        if all(any((u, a) in adj for a in I) for u in range(8) if not s >> u & 1):
            out.append(s)
    return out


def _port_code(p):
    kind, i = p
    return 6 if kind == "out" else (2 * i if kind == "L" else 2 * i + 1)


def _port_prior(p):
    kind, i = p
    return 3 if kind == "out" else i


def _wire_code(w):
    kind, j = w
    return j if kind == "v" else 8 + j


def _var_code(v):
    tag = v[0]
    if tag == "sel":
        return 1 + _port_code(v[1]) * 11 + _wire_code(v[2])
    if tag == "gate":
        return 78 + v[1] * 31 + v[2]
    if tag == "side":
        return 81 + v[1] * 31 + _port_code(v[2])
    if tag == "link":
        return 88 + v[1] * 31 + _port_code(v[2]) * 3 + v[3]
    raise ValueError(tag)


def _enc_lit(v, b):
    return 2 * _var_code(v) + (0 if b else 1)


def _and_cnf(o, a, b):
    return [[(o, False), (a, True)], [(o, False), (b, True)], [(o, True), (a, False), (b, False)]]


def _or_cnf(o, xs):
    return [[(o, False)] + [(x, True) for x in xs]] + [[(o, True), (x, False)] for x in xs]


def _side_cnf(r, p):
    prev = [j for j in range(3) if j < _port_prior(p)]
    act = [v for v in range(8) if (r >> v) & 1]
    srcs = [("sel", p, ("v", v)) for v in act] + [("link", r, p, j) for j in prev]
    out = []
    for j in prev:
        out.extend(_and_cnf(("link", r, p, j), ("sel", p, ("g", j)), ("gate", r, j)))
    out.extend(_or_cnf(("side", r, p), srcs))
    return out


def _gate_cnf(r, j):
    return (_side_cnf(r, ("L", j)) + _side_cnf(r, ("R", j))
            + _and_cnf(("gate", r, j), ("side", r, ("L", j)), ("side", r, ("R", j))))


def row_cnf_encoded(r, _base, ext):
    want = ext is not None
    cs = []
    for j in range(3):
        cs.extend(_gate_cnf(r, j))
    cs.extend(_side_cnf(r, ("out", 0)))
    cs.append([(("side", r, ("out", 0)), want)])
    return [[_enc_lit(v, b) for v, b in c] for c in cs]


def unpack_tokens_ok(F, keys, toks):
    db = {q - 1: sum(1 << l for l in c) for c, q in zip(F, keys) if q}
    neg = lambda l: l + 1 if l % 2 == 0 else l - 1
    cid = 0; mode = False; C = Fm = 0
    for x in toks:
        if not mode:
            if cid == 0:
                cid = x + 1
            elif x == 0:
                mode, Fm = True, C
            else:
                C |= 1 << x
        else:
            if x not in db:
                return False
            D = db[x]; Dp = D ^ (D & Fm)
            if Dp == 0:
                if C == 0:
                    return True
                db[cid - 1] = C; cid = 0; mode = False; C = Fm = 0
            else:
                lx = Dp.bit_length() - 1
                if Dp != (1 << lx):
                    return False
                Fm |= 1 << neg(lx)
    return False


def pack(W, toks):
    words = []
    # fuelW in misrup_ref.lean is 1024 -> up to 1023 tokens per packed word
    for i in range(0, len(toks), 1023):
        w = 1
        for t in reversed(toks[i:i + 1023]):
            w = (w << W) | t
        words.append(w)
    return words


def write_dimacs(clauses, path):
    nv = max(max(c) for c in clauses) // 2 + 1
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(str((l // 2 + 1) * (-1 if l % 2 else 1)) for l in c) + " 0\n")


def unsat_rows(R, ix):
    if not ix:
        return False
    FF = [c for j in ix for c in R[j]]
    with tempfile.TemporaryDirectory() as td:
        cnf = f"{td}/c.cnf"
        write_dimacs(FF, cnf)
        return subprocess.run(["cadical", "-q", cnf], capture_output=True, timeout=30).returncode == 20


def trace_lrat_compact(F, cnf, opts):
    """Run CaDiCaL LRAT, trim unused steps, trim intra-step dead unit propagations, and register-allocate Trie IDs!"""
    enc = lambda d: 2 * (abs(d) - 1) + (1 if d < 0 else 0)
    neg = lambda l: l + 1 if l % 2 == 0 else l - 1
    tag = "_".join(re.sub(r"[^a-zA-Z0-9]", "", o) for o in opts) or "def"
    lrat = f"{cnf}_{tag}.lrat"
    if subprocess.run(["cadical", "-q", "--lrat", "--no-binary", *opts, cnf, lrat],
                      capture_output=True, timeout=35).returncode != 20:
        return None
    L = []
    with open(lrat) as lf:
        for line in lf:
            q = line.split()
            if len(q) > 1 and q[1] == "d":
                continue
            nums = list(map(int, q))
            z = nums.index(0, 1)
            L.append((nums[0], nums[1:z], nums[z + 1:-1]))
            if z == 1:
                break
    if not L or any(any(h < 0 for h in hs) for _, _, hs in L):
        return None

    m0 = len(F)
    db = {q: sum(1 << l for l in c) for q, c in enumerate(F, 1)}

    # 1. Forward pass + intra-step backward implication-DAG hint pruning
    trimmed_steps = []  # (cid, lits_enc, [(h_id, unit_lit_or_None), ...])
    step_by_cid = {}
    for cid, lits0, hints in L:
        lits = [enc(d) for d in lits0]
        Fm0 = sum(1 << l for l in lits)
        Fm = Fm0
        used_seq = []  # (h, x_or_None, D)
        ok_conflict = False
        for h in hints:
            if h not in db:
                return None
            D = db[h]
            Dp = D ^ (D & Fm)
            if Dp == 0:
                used_seq.append((h, None, D))
                ok_conflict = True
                break
            x = Dp.bit_length() - 1
            if Dp != (1 << x):
                return None
            used_seq.append((h, x, D))
            Fm |= (1 << neg(x))
        if not ok_conflict:
            return None

        # Backward mark only hints needed for the conflict clause!
        keep_h = [False] * len(used_seq)
        keep_h[-1] = True
        req_fm = used_seq[-1][2] & ~Fm0
        for idx in range(len(used_seq) - 2, -1, -1):
            h, x, D = used_seq[idx]
            pl = neg(x)
            if (req_fm >> pl) & 1:
                keep_h[idx] = True
                req_fm &= ~(1 << pl)
                req_fm |= (D ^ (1 << x)) & ~Fm0

        pruned = [(used_seq[i][0], used_seq[i][1]) for i in range(len(used_seq)) if keep_h[i]]
        db[cid] = Fm0
        step_by_cid[cid] = len(trimmed_steps)
        trimmed_steps.append((cid, lits, pruned))
        if Fm0 == 0:
            break

    # 2. Global backward reachability from empty clause (repeated fixed-point after intra-step pruning!)
    need = {trimmed_steps[-1][0]}
    for cid, _lits, pruned in reversed(trimmed_steps):
        if cid in need:
            for h, _x in pruned:
                if h > m0:
                    need.add(h)
    kept = [st for st in trimmed_steps if st[0] in need]

    # 3. Liveness analysis & Trie slot register allocation (reuses dead slots!)
    last_use = {}
    for si, (_cid, _lits, pruned) in enumerate(kept):
        for h, _x in pruned:
            last_use[h] = si

    slot_of = {}
    keys = []
    next_slot = 1  # 1-based key q (stored at Trie index q - 1)
    for q in range(1, m0 + 1):
        if q in last_use:
            slot_of[q] = next_slot
            keys.append(next_slot)
            next_slot += 1
        else:
            keys.append(0)  # skipped by loadF!

    free_slots = []
    toks = []
    for si, (cid, lits, pruned) in enumerate(kept):
        # Allocate slot for cid BEFORE freeing hints that die at si (avoids any same-step alias)
        if cid != kept[-1][0] and cid in last_use:
            if free_slots:
                c_slot = heapq.heappop(free_slots)
            else:
                c_slot = next_slot
                next_slot += 1
        else:
            c_slot = 1  # empty clause or dead clause: cid=1 -> token 0
        slot_of[cid] = c_slot

        toks.append(c_slot - 1)
        toks.extend(lits)
        toks.append(0)
        seen_dead = set()
        for h, _x in pruned:
            hs = slot_of[h]
            toks.append(hs - 1)
            if last_use.get(h) == si and h not in seen_dead:
                seen_dead.add(h)
                heapq.heappush(free_slots, hs)

    W = max(1, max(toks + keys).bit_length())
    words = pack(W, toks)
    score = sum(len(hex(w)) + 1 for w in words)
    return score, W, keys, toks


def shrink_and_solve(R, order):
    keep = list(range(len(R)))
    if order:
        rem_set = set(keep)
        i = 0
        step = 4
        while i < len(order):
            batch = [x for x in order[i:i + step] if x in rem_set]
            cand = [x for x in keep if x not in set(batch)]
            if cand and unsat_rows(R, cand):
                keep = cand
                rem_set -= set(batch)
                i += step
            elif step > 1:
                step = 1
            else:
                i += 1
    F = [c for j in keep for c in R[j]]
    best = None
    with tempfile.TemporaryDirectory() as td:
        cnf = f"{td}/f.cnf"
        write_dimacs(F, cnf)
        opts_list = (
            ["--unsat"],
            [],
            ["--chrono=0"],
            ["--unsat", "--chrono=0"],
            ["--seed=3"],
            ["--unsat", "--seed=3"],
            ["--seed=7", "--chrono=0"],
            ["--unsat", "--seed=11"],
        )
        for o in opts_list:
            res = trace_lrat_compact(F, cnf, o)
            if res and (best is None or res[0] < best[0]):
                best = (*res, list(keep), F)
    return best


def main():
    row = json.load(open(sys.argv[1]))
    row = (row.get("gaps") or row.get("checked") or [row])[0] if "statement" not in row else row
    st, mod = row["statement"], row["module"]
    n = mod.rsplit("_", 1)[1]
    m = re.search(r"let adj : Fin 8 → Fin 8 → Prop := fun a b => (.*?); ∃ C : PEqualNP\.AndCount\.AndCountCircuit 8, C\.WellFormed ∧ C\.size ≤ 3 ∧", st, re.S)
    if not m or not st.lstrip().startswith("¬"):
        print("SKIP shape"); sys.exit(2)
    body = m[1]
    E = sorted({tuple(sorted((int(a), int(b)))) for a, b in re.findall(r"a\.val = (\d+) ∧ b\.val = (\d+)", body)})
    M = mis_rows(E)
    if len(M) > 8 and not os.environ.get("MISRUP_ALL"):
        print("SKIP |MIS|>8: misref8 owns it"); sys.exit(2)
    if not os.environ.get("MISRUP_FORCE") and any(
        sum(1 for s in M if s >> a & 1) >= 3 and sum(1 for s in M if s >> b & 1) >= 3
        and any(not s >> a & 1 and not s >> b & 1 for s in M) for a, b in E
    ):
        print("SKIP miskill owns it"); sys.exit(2)

    data = [(s, s, None) for s in M] + [(s | (1 << u), s, u) for s in M for u in range(8) if not (s >> u & 1)]
    R = [row_cnf_encoded(r, b, u) for r, b, u in data]
    full = list(range(len(R)))
    if not unsat_rows(R, full):
        print("FAIL not UNSAT"); sys.exit(3)

    rng = random.Random(int(n))
    ntries = int(os.environ.get("MISRUP_TRIES", "8"))
    orders = (
        [[], sorted(full, key=lambda j: -len(R[j])), sorted(full, key=lambda j: (data[j][2] is None, -len(R[j])))]
        + [rng.sample(full, len(full)) for _ in range(ntries)]
    )
    workers = min(len(orders), int(os.environ.get("MISRUP_WORKERS", "6")))
    best = None
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(shrink_and_solve, R, ord_) for ord_ in orders]
        for fut in as_completed(futs):
            res = fut.result()
            if res and (best is None or res[0] < best[0]):
                best = res

    if not best:
        print("FAIL no LRAT"); sys.exit(3)
    _score, W, keys, toks, keep, F = best
    data = [data[j] for j in keep]

    ref = open(REF).read()
    ref_data = "def data : List RowSpec := [" + ",\n  ".join(
        f"⟨{r}, {b}, {'none' if u is None else 'some ' + str(u)}⟩" for r, b, u in data
    ) + "]\n"
    ref = re.sub(r"def data : List RowSpec := \[.*?\]\n", lambda _: ref_data, ref, count=1, flags=re.S)
    ref = re.sub(r"def adj \(a b : Vertex\) : Prop := .*\n", lambda _: f"def adj (a b : Vertex) : Prop := {body}\n", ref, count=1)
    ref = ref.replace(f"L_meta_{REF_N}", f"L_meta_{n}")
    head, tail = ref.split("set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem unsat", 1)
    head = re.sub(r"def keysPacked : List Nat := \[.*?\]\n", "", head, flags=re.S)
    head = re.sub(r"def tracePacked : List Nat := \[.*?\]\n", "", head, flags=re.S)

    if not unpack_tokens_ok(F, keys, toks):
        print("FAIL python checker"); sys.exit(3)
    tail = tail.replace("RUP.unpack 14 keysPacked) 14 tracePacked", f"RUP.unpack {W} keysPacked) {W} tracePacked")
    # Also handle templates using checkW directly with 14
    tail = re.sub(r"\bcheckW\s+F\s+keys\s+14\b", f"checkW F keys {W}", tail)
    tail = re.sub(r"(theorem PEqualNP\.Outside\.L_meta_\d+ : ).*?( := by\n)", lambda mm: mm[1] + st + mm[2], tail, count=1, flags=re.S)
    hx = lambda ws: "[" + ", ".join(hex(w) for w in ws) + "]"
    src = (
        head
        + f"def keysPacked : List Nat := {hx(pack(W, keys))}\ndef tracePacked : List Nat := {hx(pack(W, toks))}\n\n"
        + "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem unsat"
        + tail
    )
    if len(src.encode()) >= 524288:
        print("FAIL too big", len(src.encode())); sys.exit(3)
    os.makedirs(sys.argv[2], exist_ok=True)
    path = os.path.join(sys.argv[2], f"L_meta_{n}.lean")
    open(path, "w").write(src)
    print(f"OK {path} k=0 W={W} bytes={len(src.encode())}")


if __name__ == "__main__":
    main()
