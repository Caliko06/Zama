#!/usr/bin/env python3
"""gegen.py <row.json> <out_dir>: inc7 ("Increasing seven-input function with table T: each fan-in-two AND/OR/NOT
circuit for it has an AND/OR one no larger") by gate elimination, no search (k-sandhu PR 118945 template).

Lower bound: a DP over input restrictions with the template's three rules (bOne: fixing x_i saves >=1 binary gate;
bTwo: some value of x_i saves >=2; leaf: exact bAccept on <=3 free inputs). Takes milliseconds.
Upper bound: a NOT-free circuit of at most lb+1 gates from cgp7 (the C search ub7 uses), several seeds at once.
Exits nonzero when no such circuit is found within GE_T seconds (default 15), so kgen can fall through.
Prints `OK <path> k=0`."""
import functools, json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
TPL = os.path.join(HERE, "ref", "ksandhu-118945.lean")
CGP = os.path.join(HERE, "ub7", "cgp7")
FULL = (1 << 128) - 1
WS = "[0, 15, 51, 85, 170, 204, 240, 255]"


def restrict(T, i, b):
    return sum(1 << x for x in range(128) if (T >> ((x | (1 << i)) if b else (x & ~(1 << i)))) & 1)


def dep(T, i):
    return any(((T >> x) & 1) != ((T >> (x ^ (1 << i))) & 1) for x in range(128))


@functools.lru_cache(None)
def acc(t, tg, ws):   # bAccept tg t ws, as the template defines it
    if tg in ws: return True
    if t == 0: return False
    prods = {a & b for a in ws for b in ws}
    if t == 1: return any(p == tg or p ^ 255 == tg for p in prods)
    return any(acc(t - 1, tg, tuple(sorted(set(ws) | {v, v ^ 255}))) for v in prods if v not in ws)


LIT = (0, 15, 51, 85, 170, 204, 240, 255)


def leaf(T, vs):
    vs = sorted(vs + [v for v in range(7) if v not in vs][:3 - len(vs)])
    rows = [sum(((r >> j) & 1) << vs[j] for j in range(3)) for r in range(8)]
    tg = sum(((T >> x) & 1) << r for r, x in enumerate(rows))
    return next(t for t in range(7) if acc(t, tg, LIT)), rows, tg


@functools.lru_cache(None)
def L(T):
    vs = [i for i in range(7) if dep(T, i)]
    if len(vs) <= 3:
        B, rows, tg = leaf(T, vs); return B, ("leaf", rows, tg)
    best = (-1, None)
    for i in vs:
        r = [restrict(T, i, b) for b in (0, 1)]; nc = [x not in (0, FULL) for x in r]
        for b in (0, 1):
            if nc[b] and 1 + L(r[b])[0] > best[0]: best = (1 + L(r[b])[0], ("one", i, b))
        if all(nc):
            v = 2 + min(L(r[0])[0], L(r[1])[0])
            if v > best[0]: best = (v, ("two", i))
    return best


def witness(T, K, budget):
    """NOT-free circuit with <= K gates computing T, from cgp7 seeds run in parallel."""
    t0 = time.time(); seed = T % 1000003; procs = []
    def launch():
        nonlocal seed; seed += 1
        procs.append(subprocess.Popen([CGP, str(T), str(K), str(max(budget - (time.time() - t0), 0.1)), str(seed)],
                                      stdout=subprocess.PIPE, text=True))
    for _ in range(4): launch()
    try:
        while procs and time.time() - t0 < budget:
            time.sleep(0.02)
            for p in [p for p in procs if p.poll() is not None]:
                procs.remove(p); out = p.stdout.read().split()
                if p.returncode == 0 and out:
                    n = int(out[0]); v = list(map(int, out[1:1 + 3 * n]))
                    gs = [(("and", "or", "not")[v[3 * j]], v[3 * j + 1], v[3 * j + 2]) for j in range(n)]
                    if all(g[0] != "not" for g in gs) and evaluate(gs) == T: return gs
                if time.time() - t0 < budget: launch()
    finally:
        for p in procs: p.kill()


def evaluate(gs):
    w = [sum(1 << r for r in range(128) if (r >> i) & 1) for i in range(7)]
    for op, a, b in gs: w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
    return w[-1]


def pt_diff(T, i):   # x with T(x with bit i flipped) != T(x)
    return next(x for x in range(128) if ((T >> x) & 1) != ((T >> (x ^ (1 << i))) & 1))


def pt_pair(C):      # x, y with C(x) != C(y)
    return next(x for x in range(128) if (C >> x) & 1), next(x for x in range(128) if not (C >> x) & 1)


def emit(T0):
    defs, lems, k = [], [], [0]
    def node(T, name):
        me = k[0]; k[0] += 1; v, ch = L(T)
        if ch[0] == "leaf":
            _, rows, tg = ch
            defs.append(f"private def rows_{me} : List ℕ := [{', '.join(map(str, rows))}]")
            if v == 0: lems.append(f"private theorem lower_{me} (s : ℕ) (h : BProg {name} s (baseS 7)) : 0 ≤ s := Nat.zero_le s\n"); return v, me
            lems.append(f"""private theorem lower_{me} (s : ℕ) (h : BProg {name} s (baseS 7)) : {v} ≤ s := by
  by_contra! hsmall
  have hh := bAccept_sound rows_{me} rfl h {WS} ?_
  · have he : encL {name} rows_{me} = {tg} := by decide +kernel
    rw [he] at hh
    have chk : ∀ j : Fin {v}, bAccept {tg} j {WS} = false := by decide +kernel
    rw [chk ⟨s, hsmall⟩] at hh
    contradiction
  · intro a ha
    classical
    simp only [baseS, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      pack, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl) | ⟨i, rfl | rfl⟩
    · decide +kernel
    · decide +kernel
    all_goals fin_cases i <;> decide +kernel
""")
            return v, me
        i = ch[1]; d = pt_diff(T, i)
        kids = {}
        for b in ((ch[2],) if ch[0] == "one" else (0, 1)):
            cn = f"nf_{k[0]}"; C = restrict(T, i, b)
            defs.append(f"private def {cn} (x : Fin 7 → Bool) : Bool := {name} (Function.update x {i} {'true' if b else 'false'})")
            kids[b] = (cn, C) + node(C, cn)
        if ch[0] == "one":
            b = ch[2]; _, C, _, km = kids[b]; x, y = pt_pair(C)
            lems.append(f"""private theorem lower_{me} (s : ℕ) (h : BProg {name} s (baseS 7)) : {v} ≤ s := by
  obtain ⟨t, ht, hh⟩ := bOne {name} {i} {'true' if b else 'false'} s ⟨pt 7 {d}, by decide +kernel⟩ ⟨pt 7 {x}, pt 7 {y}, by decide +kernel⟩ h
  have := lower_{km} t hh
  omega
""")
        else:
            (_, C0, _, k0), (_, C1, _, k1) = kids[0], kids[1]; x0, y0 = pt_pair(C0); x1, y1 = pt_pair(C1)
            lems.append(f"""private theorem lower_{me} (s : ℕ) (h : BProg {name} s (baseS 7)) : {v} ≤ s := by
  obtain ⟨b, t, ht, hh⟩ := bTwo {name} {i} s ⟨pt 7 {d}, by decide +kernel⟩
    (by intro b; cases b
        · exact ⟨pt 7 {x0}, pt 7 {y0}, by decide +kernel⟩
        · exact ⟨pt 7 {x1}, pt 7 {y1}, by decide +kernel⟩) h
  cases b
  · have := lower_{k0} t hh
    omega
  · have := lower_{k1} t hh
    omega
""")
        return v, me
    node(T0, "target")
    return defs, lems


def main():
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        uid = re.search(r"(L-meta-\d+)", os.path.basename(sys.argv[1]))[1]; row = next(g for g in row["gaps"] if g["id"] == uid)
    N = int(re.search(r"(\d+)$", row["id"])[1]); T = int(re.search(r"table (\d+)", row["title"])[1])
    assert all(((T >> x) & 1) <= ((T >> (x | (1 << v))) & 1) for x in range(128) for v in range(7)), "not monotone"
    t0 = time.time(); lb = L(T)[0]
    gs = witness(T, lb + 1, float(os.environ.get("GE_T", "15")))
    if not gs: sys.exit(f"FAIL ge: lb={lb}, no NOT-free circuit of <= {lb + 1} gates ({time.time() - t0:.1f}s)")
    m = len(gs); defs, lems = emit(T)
    s = open(TPL).read(); head = s[:s.index("private def target")].replace("L_meta_115004", f"L_meta_{N}")
    wg = ", ".join(f"⟨.{op}, [{a}, {b}]⟩" for op, a, b in gs)
    ns = f"PEqualNP.Outside.L_meta_{N}"
    body = (f"private def target (x : Fin 7 → Bool) : Bool := ({T} : ℕ).testBit (tableIndex x)\n" + "\n".join(defs) + "\n\n"
            + "\n".join(lems) + f"""
private def witness : Circuit := ⟨[{wg}], {7 + m - 1}⟩
private theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness]
set_option maxHeartbeats 800000 in
private theorem witness_eval (x : Fin 7 → Bool) :
    witness.eval (List.ofFn x) = target x := by
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e, x 5 = f, x 6 = g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    decide


end {ns}

theorem {ns} : {row['statement'].strip()} := by
  intro s hs
  rcases hs with ⟨C, hC, hsize, heval⟩
  by_cases hm : PEqualNP.MetaComplexity.Monotone2 C
  · exact ⟨C, hm, hsize, heval⟩
  · obtain ⟨t, ht, hp⟩ := {ns}.bprog_of_circuit C hC {ns}.target heval
    have hbinary := {ns}.lower_0 t hp
    have hstrict := {ns}.binCount_lt hC hm
    exact ⟨{ns}.witness, {ns}.witness_mono,
      (show {m} ≤ s by omega), {ns}.witness_eval⟩
""")
    os.makedirs(out, exist_ok=True); path = os.path.join(out, f"L_meta_{N}.lean")
    open(path, "w").write(head + body)
    print(f"[gegen {time.time() - t0:.1f}s] lb={lb} m={m}", file=sys.stderr)
    print(f"OK {path} k=0")


if __name__ == "__main__":
    main()
