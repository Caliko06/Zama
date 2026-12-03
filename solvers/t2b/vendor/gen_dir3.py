#!/usr/bin/env python3
"""Generate a Lean proof for a 'direction 3' positive step of pequalnp.com:

  for the monotone six-input f with table HI * 2^32 + LO, every AND/OR/NOT circuit of fan-in at
  most two has an AND/OR circuit no larger.

Method (from the accepted project proof L_meta_12230, Apache-2.0): a circuit with a NOT gate has
at most size-1 binary gates; fixing one input to false removes at least one more; a search the
kernel runs (`search B rows5 = false`) shows the five-input restriction needs more than B binary
gates even with free complements.  So size >= B + 3 = m, the size of the AND/OR witness.

usage:
  gen_dir3.py --json <.pnp/L-meta-N.json> [--out FILE]          statement, module from the lease
  gen_dir3.py --table HI LO --module L_meta_N [--out FILE]       statement derived from the table
Prints a one-line verdict; exits 1 when no proof of this shape was found."""
import argparse, json, os, random, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from leansearch import search, words  # noqa: E402

STMT = ("∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit ({hi} * 2 ^ 32 + {lo}) "
        "(∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, "
        "PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = "
        "Nat.testBit ({hi} * 2 ^ 32 + {lo}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)")


def die(msg):
    print("NO PROOF: " + msg)
    sys.exit(1)


def best_restriction(arg):
    """For f with input idx fixed to c: the largest B the kernel search rejects over the sample pair
    sets tried, with what the template needs; None when the restriction is unusable."""
    T, idx, c = arg
    f = lambda r: (T >> r) & 1
    t5 = restrict(f, idx, c)
    if t5 in (0, (1 << 32) - 1):
        return None
    ydiff = next((y for y in range(32) if f((y & ((1 << idx) - 1)) | ((y >> idx) << (idx + 1)))
                  != f((y & ((1 << idx) - 1)) | ((y >> idx) << (idx + 1)) | 1 << idx)), None)
    if ydiff is None:
        return None
    y0 = next(y for y in range(32) if not t5 >> y & 1)
    y1 = next(y for y in range(32) if t5 >> y & 1)
    best = None
    for n, (how, P) in enumerate(pair_sets(t5)):
        if n >= 40:
            break
        W = words(5, P)
        if len(set(W)) < 5:
            continue
        Bmax = largest_rejecting(W)
        if best is None or Bmax > best[0]:
            best = (Bmax, idx, c, how, P, t5, ydiff, y0, y1)
    return best


def prune(gates, n=6):
    """The gates the output (last gate) depends on, renumbered, in the same order."""
    need, keep = {n + len(gates) - 1}, []
    for j in range(len(gates) - 1, -1, -1):
        if n + j in need:
            keep.append(j)
            need.update(gates[j][1:])
    keep.reverse()
    wire = {i: i for i in range(n)}
    out = []
    for j in keep:
        op, a, b = gates[j]
        wire[n + j] = n + len(out)
        out.append((op, wire[a], wire[b]))
    return out


def sat_witnesses(T, top, tag, timeout, below=3, below_timeout=45):
    """The smallest AND/OR circuit for T that SAT finds at sizes top, top-1, ..., top-below, all
    solved at once (dead gates allowed, so size s is satisfiable whenever some circuit of at most
    s gates exists). None if none at top."""
    import gen_circ
    from concurrent.futures import ThreadPoolExecutor
    rows = {r: (T >> r) & 1 for r in range(64)}
    opts = dict(allow_not=False, none_dead=False, some_not=False, not_on_gate=False)
    sizes = [s for s in range(top, top - below - 1, -1) if s >= 3]
    with ThreadPoolExecutor(len(sizes)) as ex:
        res = list(ex.map(lambda s: gen_circ.solve(6, s, rows, opts, timeout if s == top else below_timeout,
                                                    "dir3_%s" % tag), sizes))
    found = [prune([(op, ins[0], ins[1]) for op, ins in g]) for g, _ in res if g]
    return min(found, key=len) if found else None


def find_witness(hi, lo, s, timeout, cores=12):
    """An AND/OR circuit with exactly s gates, by the C search split over `cores` processes; the
    first one found stops the rest. None when every part finished without one, or on timeout."""
    exe = os.path.join(HERE, "minckt")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(exe + ".c"):
        subprocess.run(["cc", "-O3", "-march=native", "-o", exe, exe + ".c"], check=True)
    procs = [subprocess.Popen([exe, "0", str(s), str(cores), str(p), str(hi), str(lo), str(p + 1)], stdout=subprocess.PIPE, text=True)
             for p in range(cores)]
    found, start = None, time.time()
    try:
        while procs and found is None and time.time() - start < timeout:
            for p in list(procs):
                if p.poll() is not None:
                    out = p.stdout.read()
                    hit = [l for l in out.splitlines() if l.startswith("FOUND")]
                    if hit:
                        found = hit[0]
                    procs.remove(p)
            time.sleep(0.05)
    finally:
        for p in procs:
            p.kill()
    if not found:
        return None, not procs  # exhausted: every part finished without a circuit
    return [(m.group(2), int(m.group(3)), int(m.group(4)))
            for m in re.finditer(r"w(\d+)=(and|or)\(w(\d+),w(\d+)\)", found)], False


def largest_rejecting(W, cap=9):
    """Largest B <= cap with search B W = false (search is monotone in B), or -1."""
    best = -1
    for B in range(0, cap + 1):
        if search(B, W):
            break
        best = B
    return best


def evaluate(gates, x):
    w = [(x >> i) & 1 for i in range(6)]
    for op, a, b in gates:
        w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
    return w[-1]


def restrict(f, idx, c=0):
    """Table of y -> f(insAt idx c y) on five inputs."""
    t = 0
    for y in range(32):
        x = (y & ((1 << idx) - 1)) | ((y >> idx) << (idx + 1)) | (c << idx)
        t |= f(x) << y
    return t


def pair_sets(t5, tries=300, seed=1):
    T = [r for r in range(32) if t5 >> r & 1]
    N = [r for r in range(32) if not t5 >> r & 1]
    exact = [(a, b) for a in T for b in N]
    if len(exact) <= 64:
        yield "exact", exact
        return
    tt = lambda r: t5 >> r & 1
    mins = [r for r in T if all(not tt(r & ~(1 << i)) for i in range(5) if r >> i & 1)]
    maxf = [r for r in N if all(tt(r | 1 << i) for i in range(5) if not r >> i & 1)]
    adj = []
    for t in mins:
        for i in range(5):
            if t >> i & 1:
                adj.append((t, t & ~(1 << i)))
    for f in maxf:
        for i in range(5):
            if not f >> i & 1:
                adj.append((f | 1 << i, f))
    adj = list(dict.fromkeys(adj))
    cross = [(a, b) for a in mins for b in maxf if (a, b) not in adj]
    if len(adj) <= 64:
        yield "adjacent+cross", (adj + cross)[:64]
    rng = random.Random(seed)
    for _ in range(tries):
        base = adj if len(adj) <= 48 else rng.sample(adj, 48)
        rest = [p for p in exact if p not in base]
        yield "random", base + rng.sample(rest, min(64 - len(base), len(rest)))


def lean_witness(gates):
    items = ["⟨.%s, [%d, %d]⟩" % (op, a, b) for op, a, b in gates]
    lines, cur = [], []
    for it in items:
        cur.append(it)
        if len(cur) == 4:
            lines.append(", ".join(cur)); cur = []
    if cur:
        lines.append(", ".join(cur))
    return "⟨[" + ",\n    ".join(lines) + "], %d⟩" % (6 + len(gates) - 1)


# ---- V4 LowerBin + decisive-boundary SA pipeline ----

MAX_LEAN_BYTES = 524288  # CI / pnp.sh cap (512 KB)


def _bits_needed(mx):
    b = 1
    while (1 << b) <= mx:
        b += 1
    return b


def _pack_cursor(cur_lists):
    max_sz = max((len(l) for l in cur_lists), default=0)
    max_tok = max((t for l in cur_lists for t, _ in l), default=0)
    max_code = max((c for l in cur_lists for _, c in l), default=0)
    size_bits = _bits_needed(max_sz)
    size_mask = (1 << size_bits) - 1
    tok_bits = _bits_needed(max_tok)
    tok_mask = (1 << tok_bits) - 1
    code_bits = _bits_needed(max_code)
    w = tok_bits + code_bits
    w_mask = (1 << w) - 1
    data, cur_off, entries = 0, 0, []
    for l in cur_lists:
        entries.append((cur_off << size_bits) | len(l))
        for t, c in l:
            data |= ((c << tok_bits) | t) << (cur_off * w)
            cur_off += 1
    idx_w = _bits_needed(max(entries, default=0))
    idx_mask = (1 << idx_w) - 1
    index = 0
    for p, e in enumerate(entries):
        index |= e << (p * idx_w)
    return f"unpackCursorV4 {hex(index)} {hex(data)} {idx_w} {idx_mask} {size_bits} {size_mask} {tok_bits} {tok_mask} {w} {w_mask}"


def _pack_forest(forest):
    if not forest:
        return "fun _ => (0, 0)"
    p_bits = _bits_needed(max(p for p, _ in forest))
    t_bits = _bits_needed(max(t for _, t in forest))
    w = p_bits + t_bits
    data = 0
    for i, (p, t) in enumerate(forest):
        data |= ((p << t_bits) | t) << (i * w)
    return f"unpackForestF {hex(data)} {p_bits} {t_bits}"


def _ensure_bin(name):
    exe = os.path.join(HERE, name)
    src = exe + ".c"
    if not os.path.exists(exe) or (os.path.exists(src) and os.path.getmtime(exe) < os.path.getmtime(src)):
        subprocess.run(["clang", "-O3", "-march=native", "-o", exe, src], check=True)
    return exe


def _v4_probe_lb(v4_exe, hi, lo):
    r = subprocess.run([v4_exe, str(hi), str(lo), "0"], capture_output=True, text=True, timeout=30)
    lbs = [int(x) for x in re.findall(r"ROOT LowerBin = (\d+)", r.stdout)]
    return max(lbs) if lbs else 0


def _v4_find_witness(sa_exe, hi, lo, S, secs=1.5, workers=8):
    from concurrent.futures import ThreadPoolExecutor
    procs = []
    try:
        with ThreadPoolExecutor(workers) as ex:
            def run_one(seed):
                p = subprocess.Popen([sa_exe, str(hi), str(lo), str(S), str(secs), str(seed)],
                                     stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
                procs.append(p)
                out, _ = p.communicate()
                if p.returncode == 0 and "FOUND" in out:
                    return [(m.group(1), int(m.group(2)), int(m.group(3)))
                            for m in re.finditer(r"(and|or)\((\d+),(\d+)\)", out)]
                return None
            futs = [ex.submit(run_one, s + 1) for s in range(workers)]
            for fut in futs:
                res = fut.result()
                if res:
                    for p in procs:
                        if p.poll() is None:
                            p.terminate()
                    return res
    finally:
        for p in procs:
            if p.poll() is None:
                p.kill()
    return None


def _emit_v4_lean(cert_json, mod_name, hi, lo, gates, stmt):
    tpl_path = os.path.join(HERE, "template_v4.lean")
    if not os.path.exists(tpl_path):
        return None
    d = json.load(open(cert_json))
    subs = d["subs"]
    root_idx = len(subs) - 1
    assert subs[root_idx]["dim"] == 6
    out = [open(tpl_path, encoding="utf-8").read().replace("{{MOD}}", mod_name)]
    for s in subs:
        i = s["idx"]
        is_root = (i == root_idx)
        m_expr = "fullMask" if is_root else s["mask"]
        s_expr = "rootStock" if is_root else "[" + ", ".join(s["stock"]) + "]"
        if not is_root:
            out.append(f"def m_{i} : Nat := {m_expr}\n")
            out.append(f"def s_{i} : List Nat := {s_expr}\n")
        out.append(f"def g_{i} : Nat := {s['goal']}\n")
        out.append(f"def ep_{i} : Nat := {hex(int(s['ep'], 16))}\n")
        out.append(f"theorem epk_{i} : ep_{i} = edgePack {m_expr} g_{i} := by decide +kernel\n")
        bds = s["bds"]
        if not bds:
            out.append(f"def bds_{i} : List (Nat × List Nat × Nat × Nat) := []\n")
            out.append(f"theorem kn_{i} : KnownBin bds_{i} := by intro b hb; simp [bds_{i}] at hb\n")
            out.append(f"theorem sub_{i} : ∀ b ∈ bds_{i}, {m_expr} &&& b.1 = b.1 := by intro b hb; simp [bds_{i}] at hb\n")
            out.append(f"theorem gl_{i} : ∀ b ∈ bds_{i}, canon b.1 g_{i} = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_{i}] at hb\n")
        else:
            bds_str = ", ".join(f"(m_{j}, s_{j}, {subs[j]['lower']}, g_{j})" for j in bds)
            rfls = " | ".join(["rfl"] * len(bds))
            out.append(f"def bds_{i} : List (Nat × List Nat × Nat × Nat) := [{bds_str}]\n")
            out.append(f"theorem kn_{i} : KnownBin bds_{i} := by\n")
            out.append(f"  intro b hb; simp only [bds_{i}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls}\n")
            for j in bds:
                out.append(f"  · exact lb_{j}\n")
            out.append(f"theorem sub_{i} : ∀ b ∈ bds_{i}, {m_expr} &&& b.1 = b.1 := by intro b hb; simp only [bds_{i}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls} <;> decide +kernel\n")
            out.append(f"theorem gl_{i} : ∀ b ∈ bds_{i}, canon b.1 g_{i} = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_{i}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls} <;> decide +kernel\n")
        ncnt, curs = s["ncnt"], s["curs"]
        if ncnt == 0 and not curs[0]:
            out.append(f"def cur_{i} : Nat → List (Nat × Nat) := fun _ => []\n")
        elif len(curs) <= 32:
            out.append(f"def cur_{i} : Nat → List (Nat × Nat) := {_pack_cursor(curs)}\n")
        else:
            chunks = [curs[c:c+32] for c in range(0, len(curs), 32)]
            for ci, ch in enumerate(chunks):
                out.append(f"def cc_{i}_{ci} : Nat → List (Nat × Nat) := {_pack_cursor(ch)}\n")
            expr = f"cc_{i}_{len(chunks)-1} (Nat.sub p {32*(len(chunks)-1)})"
            for ci in range(len(chunks) - 2, -1, -1):
                arg = "p" if ci == 0 else f"(Nat.sub p {32*ci})"
                expr = f"Bool.rec ({expr}) (cc_{i}_{ci} {arg}) (Nat.blt p {32*(ci+1)})"
            out.append(f"def cur_{i} : Nat → List (Nat × Nat) := fun p => {expr}\n")
        out.append(f"def f_{i} : Nat → Nat × Nat := {_pack_forest(s['forest'])}\n")
        fuel = s["lower"] - 1
        m_var = "fullMask" if is_root else f"m_{i}"
        s_var = "rootStock" if is_root else f"s_{i}"
        out.append("set_option maxHeartbeats 0 in\n")
        out.append(f"theorem rc_{i} : dagCheckRootsV4 {m_var} g_{i} ep_{i} {ncnt} bds_{i} (dagTraceF {m_var} {s_var} {fuel} f_{i}) (cur_{i} 0) {s_var} {fuel} = true := by decide +kernel\n")
        if ncnt == 0:
            out.append(f"theorem nc_{i} : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 {m_var} g_{i} ep_{i} bds_{i} 0 (dagTraceF {m_var} {s_var} {fuel} f_{i}) cur_{i} i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)\n")
        elif ncnt <= 32:
            out.append("set_option maxHeartbeats 0 in\n")
            out.append(f"theorem nb_{i} : treeBlockF 0 {ncnt} (dagCheckNodeV4 {m_var} g_{i} ep_{i} bds_{i} {ncnt} (dagTraceF {m_var} {s_var} {fuel} f_{i}) cur_{i}) = true := by decide +kernel\n")
            out.append(f"theorem nc_{i} : ∀ i, 0 ≤ i → i < {ncnt} → (dagCheckNodeV4 {m_var} g_{i} ep_{i} bds_{i} {ncnt} (dagTraceF {m_var} {s_var} {fuel} f_{i}) cur_{i}) i = true := fun _ h1 h2 => treeBlockF_at nb_{i} h1 h2\n")
        else:
            n_blocks = (ncnt + 31) // 32
            for bi in range(n_blocks):
                out.append("set_option maxHeartbeats 0 in\n")
                out.append(f"theorem nb_{i}_{bi} : treeBlockF {bi*32} {min((bi+1)*32, ncnt)} (dagCheckNodeV4 {m_var} g_{i} ep_{i} bds_{i} {ncnt} (dagTraceF {m_var} {s_var} {fuel} f_{i}) cur_{i}) = true := by decide +kernel\n")
            prev = f"(fun _ h1 h2 => treeBlockF_at nb_{i}_0 h1 h2)"
            for bi in range(1, n_blocks):
                out.append(f"theorem nj_{i}_{bi} : ∀ i, 0 ≤ i → i < {min((bi+1)*32, ncnt)} → (dagCheckNodeV4 {m_var} g_{i} ep_{i} bds_{i} {ncnt} (dagTraceF {m_var} {s_var} {fuel} f_{i}) cur_{i}) i = true := block_join {prev} (fun _ h1 h2 => treeBlockF_at nb_{i}_{bi} h1 h2)\n")
                prev = f"nj_{i}_{bi}"
            out.append(f"theorem nc_{i} : ∀ i, 0 ≤ i → i < {ncnt} → (dagCheckNodeV4 {m_var} g_{i} ep_{i} bds_{i} {ncnt} (dagTraceF {m_var} {s_var} {fuel} f_{i}) cur_{i}) i = true := {prev}\n")
        out.append(f"theorem lb_{i} : LowerBin {m_var} {s_var} g_{i} {s['lower']} :=\n")
        out.append(f"  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_{i} kn_{i} sub_{i} gl_{i} rc_{i} nc_{i}\n\n")
    m_sz = len(gates)
    wg_str = ", ".join(f"⟨GateOp.{op}, [{a}, {b}]⟩" for op, a, b in gates)
    out.append(f"def wg : List Gate := [{wg_str}]\n")
    rfl_w = " | ".join(["rfl"] * m_sz)
    out.append(f"theorem wfits : Monotone2 ⟨wg, {5 + m_sz}⟩ := by\n")
    out.append(f"  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg\n")
    out.append(f"  rcases hg with {rfl_w} <;> simp\n")
    out.append(f"theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, {5 + m_sz}⟩ (List.ofFn x) = Nat.testBit ({hi} * 2 ^ 32 + {lo}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by\n")
    out.append("  decide +kernel\n")
    out.append(f"theorem root_lb : LowerBin fullMask rootStock (canon fullMask ({hi} * 2 ^ 32 + {lo})) ({m_sz} - 1) := by\n")
    out.append(f"  rw [show canon fullMask ({hi} * 2 ^ 32 + {lo}) = g_{root_idx} by decide]\n")
    out.append(f"  exact lb_{root_idx}\n\n")
    out.append(f"end PEqualNP.Outside.{mod_name}\n\n")
    out.append(f"theorem PEqualNP.Outside.{mod_name} : {stmt} :=\n")
    out.append(f"  PEqualNP.Outside.{mod_name}.table2_from_lowerBin ({hi} * 2 ^ 32 + {lo}) {m_sz} PEqualNP.Outside.{mod_name}.root_lb PEqualNP.Outside.{mod_name}.wg {5 + m_sz} rfl PEqualNP.Outside.{mod_name}.wfits PEqualNP.Outside.{mod_name}.weval\n")
    return "".join(out)


def try_v4(hi, lo, T, module, stmt, out, timeout):
    """Attempt fast V4 LowerBin + decisive-boundary SA proof under 512 KB. Returns True if written."""
    import tempfile
    if not os.path.exists(os.path.join(HERE, "template_v4.lean")):
        return False
    t0 = time.time()
    v4_exe = _ensure_bin("v4_gen")
    sa_exe = _ensure_bin("sa6_dec")
    lb = _v4_probe_lb(v4_exe, hi, lo)
    if lb < 3:
        return False
    # Exact valid witness size window is [lb, lb + 1] (try lb + 2 only in case pruning drops dead gates).
    gates = None
    for S in (lb, lb + 1, lb + 2):
        rem = timeout - (time.time() - t0)
        if rem < 2:
            break
        raw_g = _v4_find_witness(sa_exe, hi, lo, S, secs=min(2.0 if S <= lb + 1 else 1.2, rem / 2.0), workers=8)
        if raw_g:
            pruned = prune(raw_g)
            if len(pruned) - 1 <= lb and all(evaluate(pruned, x) == ((T >> x) & 1) for x in range(64)):
                gates = pruned
                break
    if gates is None or len(gates) < 3 or len(gates) - 1 > lb:
        return False
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tf:
        jpath = tf.name
    try:
        r = subprocess.run([v4_exe, str(hi), str(lo), str(len(gates) - 1), "--json", jpath],
                           capture_output=True, text=True, timeout=30)
        if r.returncode != 0 or not os.path.exists(jpath) or os.path.getsize(jpath) == 0:
            return False
        text = _emit_v4_lean(jpath, module, hi, lo, gates, stmt)
    finally:
        if os.path.exists(jpath):
            os.remove(jpath)
    if not text or len(text.encode("utf-8")) >= MAX_LEAN_BYTES:
        return False
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    open(out, "w", encoding="utf-8").write(text)
    print("PROOF: %s v4 m=%d lb=%d bytes=%d in %.1fs -> %s"
          % (module, len(gates), lb, len(text.encode("utf-8")), time.time() - t0, out))
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json")
    ap.add_argument("--table", nargs=2, type=int)
    ap.add_argument("--module")
    ap.add_argument("--out")
    ap.add_argument("--timeout", type=float, default=900, help="seconds for the first witness search")
    ap.add_argument("--max-b", type=int, default=7, help="largest kernel bound to use (B=7: about 3.5 min of Lean check)")
    a = ap.parse_args()
    args_timeout = a.timeout
    if a.json:
        g = json.load(open(a.json))["gap"]
        stmt, module = g["statement"], g["module"].split(".")[-1]
        m = re.search(r"Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)", stmt)
        if not m:
            die("not a six-input table statement")
        hi, lo = int(m.group(1)), int(m.group(2))
        if stmt != STMT.format(hi=hi, lo=lo):
            die("statement is not the direction-3 positive shape")
        out = a.out or os.path.join(os.path.expanduser(os.environ.get("PNP_REPO", "~/pnp-claude")), g["file"])
    else:
        hi, lo = a.table
        module = a.module
        stmt = STMT.format(hi=hi, lo=lo)
        out = a.out or os.path.join(HERE, "out", module + ".lean")
    T = hi * 2 ** 32 + lo
    f = lambda r: (T >> r) & 1
    if not all(f(r) <= f(r | 1 << i) for r in range(64) for i in range(6)):
        die("f is not monotone")
    t0 = time.time()
    if try_v4(hi, lo, T, module, stmt, out, args_timeout):
        return
    # Fallback to V1 if V4 didn't close or exceeded 512 KB.
    # 1. The strongest kernel-checkable bound: for each input fixed to false, the largest B whose
    #    search rejects on some sample of 64 (true row, false row) pairs.
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(12) as ex:
        cands = [r for r in ex.map(best_restriction, [(T, i, c) for c in (0, 1) for i in range(6)]) if r]
    best = max(cands, key=lambda r: r[0]) if cands else None  # (Bmax, idx, c, how, P, t5, ydiff, y0, y1)
    if best is None or best[0] < 0:
        die("no usable restriction")
    Bmax, idx, c, how, P, t5, ydiff, y0, y1 = best
    Bmax = min(Bmax, a.max_b)
    # 2. An AND/OR witness of at most Bmax + 3 gates. Any such circuit proves the claim (B = m - 3 is at
    #    most Bmax, so the kernel search rejects), and a smaller one makes the Lean check faster. SAT
    #    first, from Bmax + 3 down while it keeps finding one; then the exhaustive search, sizes upward.
    gates = sat_witnesses(T, Bmax + 3, module, args_timeout)
    for s in ([] if gates else range(1, Bmax + 4)):
        g, exhausted = find_witness(hi, lo, s, timeout=args_timeout)
        if g is not None:
            gates = g
            break
        if not exhausted:
            die("witness search at size %d timed out after %.0fs" % (s, args_timeout))
    if gates is None:
        die("every AND/OR circuit needs more than %d gates, beyond the kernel bound (B at most %d)" % (Bmax + 3, Bmax))
    if len(gates) < 3:
        die("witness of %d gates: too small for this proof shape" % len(gates))
    if not all(evaluate(gates, x) == f(x) for x in range(64)):
        die("witness check failed (search bug)")
    m = len(gates)
    B = m - 3
    W = words(5, P)
    assert not search(B, W)
    text = open(os.path.join(HERE, "template_dir3.lean"), encoding="utf-8").read()
    rows = "[" + ",\n   ".join("0x%032x" % w for w in W) + "]"
    for k, v in (("{{MOD}}", module), ("{{STMT}}", "(" + stmt + ")"), ("{{B}}", str(B)),
                 ("{{F5}}", str(t5)), ("{{ROWS5}}", rows), ("{{HI}}", str(hi)), ("{{LO}}", str(lo)),
                 ("{{IDX}}", str(idx)), ("{{C}}", "true" if c else "false"), ("{{YDIFF}}", str(ydiff)), ("{{Y0}}", str(y0)),
                 ("{{Y1}}", str(y1)), ("{{WITNESS}}", lean_witness(gates)), ("{{M}}", str(m))):
        text = text.replace(k, v)
    assert "{{" not in text
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    open(out, "w", encoding="utf-8").write(text)
    print("PROOF: %s m=%d B=%d (Bmax %d) idx=%d:=%s pairs=%s(%d) in %.0fs -> %s"
          % (module, m, B, Bmax, idx, "true" if c else "false", how, len(P), time.time() - t0, out))


if __name__ == "__main__":
    main()
