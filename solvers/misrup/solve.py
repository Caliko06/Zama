#!/usr/bin/env python3
"""misrup.py <row.json> <out_dir>: 'Eight-vertex ...: MIS partial function needs more than 3 monotone ANDs' (refute, size<=3 impossible)
via the RUP-in-Lean route (template sol/templates/misrup_ref.lean, L-meta-137781 rival file, generic checker verbatim).
Per unit: adj + data (all MIS rows + all one-vertex extensions) -> F by `#eval` on the Air -> cadical LRAT -> token trace
(format reverse-engineered and checked by a Python clone of RUP.checkW) -> packed. Prints OK <path> k=0, exit 2 shape, 3 SAT/fail."""
import json, os, re, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
REF = os.path.join(HERE, "templates", "misrup_ref.lean"); REF_N = "137781"
AIR = "angel1@100.123.252.86"; AK = ["-o", "BatchMode=yes", "-o", "ConnectTimeout=8", "-i", os.path.expanduser("~/.ssh/id_air")]
CLONE = os.environ.get("MISRUP_CLONE", "pnp-cal3")

def lean_air(src, tag):
    p = subprocess.run(["ssh", *AK, AIR, f"export PATH=$HOME/.elan/bin:$PATH; mkdir -p ~/c4sat/mr; f=~/c4sat/mr/{tag}.lean; cat > $f; cd ~/{CLONE}/lean && perl -e 'alarm 280; exec @ARGV' lake env lean $f 2>&1; echo RC=$?"],
                       input=src, capture_output=True, text=True, timeout=300)
    return p.stdout

def mis_rows(E):
    adj = {(a, b) for a, b in E} | {(b, a) for a, b in E}; out = []
    for s in range(256):
        I = [v for v in range(8) if s >> v & 1]
        if any((a, b) in adj for a in I for b in I): continue
        if all(any((u, a) in adj for a in I) for u in range(8) if u not in I): out.append(s)
    return out

def unpack_tokens_ok(F, keys, toks):
    db = {q - 1: sum(1 << l for l in c) for c, q in zip(F, keys) if q}
    neg = lambda l: l + 1 if l % 2 == 0 else l - 1
    cid = 0; mode = False; C = Fm = P = 0
    for x in toks:
        if not mode:
            if cid == 0: cid = x + 1
            elif x == 0: mode, Fm, P = True, C, 0
            else: C |= 1 << x
        elif P == 0:
            if x not in db: return False
            D = db[x]; Dp = D ^ (D & Fm)
            if Dp == 0:
                if C == 0: return True
                db[cid - 1] = C; cid = 0; mode = False; C = Fm = P = 0
            else: P = Dp
        else:
            if P != 1 << x: return False
            Fm |= 1 << neg(x); P = 0
    return False

def pack(W, toks):
    words = []
    for i in range(0, len(toks), 1000):
        w = 1
        for t in reversed(toks[i:i + 1000]): w = (w << W) | t
        words.append(w)
    return words

def main():
    row = json.load(open(sys.argv[1])); row = (row.get("gaps") or row.get("checked") or [row])[0] if "statement" not in row else row
    st, mod = row["statement"], row["module"]; n = mod.rsplit("_", 1)[1]
    m = re.search(r"let adj : Fin 8 → Fin 8 → Prop := fun a b => (.*?); ∃ C : PEqualNP\.AndCount\.AndCountCircuit 8, C\.WellFormed ∧ C\.size ≤ 3 ∧", st, re.S)
    if not m or not st.lstrip().startswith("¬"): print("SKIP shape"); sys.exit(2)
    body = m[1]
    E = sorted({tuple(sorted((int(a), int(b)))) for a, b in re.findall(r"a\.val = (\d+) ∧ b\.val = (\d+)", body)})
    M = mis_rows(E)
    if len(M) > 8 and not os.environ.get("MISRUP_ALL"): print("SKIP |MIS|>8: misref8 owns it"); sys.exit(2)
    adjs = {(a, b) for a, b in E} | {(b, a) for a, b in E}
    if any(sum(1 for s in M if s >> a & 1) >= 3 and sum(1 for s in M if s >> b & 1) >= 3 and any(not s >> a & 1 and not s >> b & 1 for s in M) for a, b in E):
        print("SKIP miskill owns it"); sys.exit(2)
    data = [(s, s, None) for s in M] + [(s | 1 << u, s, u) for s in M for u in range(8) if not s >> u & 1]
    ref = open(REF).read()
    ref = re.sub(r"def data : List RowSpec := \[.*?\]\n", "def data : List RowSpec := [" + ",\n  ".join(f"⟨{r}, {b}, {'none' if u is None else 'some ' + str(u)}⟩" for r, b, u in data) + "]\n", ref, count=1, flags=re.S)
    ref = re.sub(r"def adj \(a b : Vertex\) : Prop := .*\n", lambda _: f"def adj (a b : Vertex) : Prop := {body}\n", ref, count=1)
    ref = ref.replace(f"L_meta_{REF_N}", f"L_meta_{n}")
    head, tail = ref.split("set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem unsat", 1)
    head = re.sub(r"def keysPacked : List Nat := \[.*?\]\n", "", head, flags=re.S); head = re.sub(r"def tracePacked : List Nat := \[.*?\]\n", "", head, flags=re.S)
    o = lean_air(head + f"\n#eval IO.println (repr (data.map (fun d => (rowCNF d).map (List.map encodeLit))))\nend\nend PEqualNP.Outside.L_meta_{n}\n", f"F_{n}")
    try: i = o.index("[[["); R = json.loads(re.sub(r"\s+", "", o[i:o.index("]]]", i) + 3]))
    except ValueError: print("FAIL eval", o[-300:]); sys.exit(3)
    keep = list(range(len(R)))
    def unsat(ix):
        FF = [c for j in ix for c in R[j]]; nv = max(max(c) for c in FF) // 2 + 1; td = tempfile.mkdtemp()
        with open(f"{td}/c.cnf", "w") as f:
            f.write(f"p cnf {nv} {len(FF)}\n")
            for c in FF: f.write(" ".join(str((l // 2 + 1) * (-1 if l % 2 else 1)) for l in c) + " 0\n")
        return subprocess.run(["cadical", "-q", f"{td}/c.cnf"], capture_output=True, timeout=60).returncode == 20
    if not unsat(keep): print("FAIL not UNSAT"); sys.exit(3)
    enc = lambda d: 2 * (abs(d) - 1) + (1 if d < 0 else 0)
    neg = lambda l: l + 1 if l % 2 == 0 else l - 1
    def trace(F, cnf, opts):   # cadical LRAT, trimmed backwards from the empty clause, -> checker tokens
        lrat = cnf + "".join(opts) + ".lrat"
        if subprocess.run(["cadical", "-q", "--lrat", "--no-binary", *opts, cnf, lrat], capture_output=True, timeout=60).returncode != 20: return None
        L = []
        for line in open(lrat):
            q = line.split()
            if len(q) > 1 and q[1] == "d": continue
            nums = list(map(int, q)); z = nums.index(0, 1); L.append((nums[0], nums[1:z], nums[z + 1:-1]))
            if z == 1: break
        need = {L[-1][0]}; m0 = len(F)
        for cid, _, h in reversed(L):
            if cid in need: need.update(x for x in h if x > m0)
        db = {q: sum(1 << l for l in c) for q, c in enumerate(F, 1)}; toks = []
        for cid, lits0, hints in (x for x in L if x[0] in need):
            if any(h < 0 for h in hints): return None
            lits = [enc(d) for d in lits0]; toks += [cid - 1] + lits + [0]; Fm = sum(1 << l for l in lits)
            for h in hints:
                D = db[h]; Dp = D ^ (D & Fm); toks.append(h - 1)
                if Dp == 0: break
                x = Dp.bit_length() - 1
                if Dp != 1 << x: return None
                toks.append(x); Fm |= 1 << neg(x)
            db[cid] = sum(1 << l for l in lits)
        return toks
    import random
    rng = random.Random(int(n)); best = None; full = keep
    orders = [sorted(full, key=lambda j: -len(R[j])), sorted(full, key=lambda j: len(R[j]))] + [rng.sample(full, len(full)) for _ in range(int(os.environ.get("MISRUP_TRIES", "10")))]
    for order in [[]] + orders:
        keep = list(full)
        for j in order:
            t = [x for x in keep if x != j]
            if t and unsat(t): keep = t
        F = [c for j in keep for c in R[j]]; nv = max(max(c) for c in F) // 2 + 1
        td = tempfile.mkdtemp(); cnf = f"{td}/f.cnf"
        with open(cnf, "w") as f:
            f.write(f"p cnf {nv} {len(F)}\n")
            for c in F: f.write(" ".join(str((l // 2 + 1) * (-1 if l % 2 else 1)) for l in c) + " 0\n")
        for o in (["--unsat"], [], ["--seed=3"], ["--unsat", "--seed=3"], ["--seed=7"], ["--unsat", "--seed=11"]):
            t = trace(F, cnf, o)
            if t and (best is None or len(t) < len(best[0])): best = (t, list(keep), F)
    if not best: print("FAIL no LRAT"); sys.exit(3)
    toks, keep, F = best
    data = [data[j] for j in keep]
    ref_data = "def data : List RowSpec := [" + ",\n  ".join(f"⟨{r}, {b}, {'none' if u is None else 'some ' + str(u)}⟩" for r, b, u in data) + "]\n"
    head = re.sub(r"def data : List RowSpec := \[.*?\]\n", lambda _: ref_data, head, count=1, flags=re.S)
    keys = list(range(1, len(F) + 1))
    W = max(14, max(toks + keys).bit_length())
    if not unpack_tokens_ok(F, keys, toks): print("FAIL python checker"); sys.exit(3)
    tail = tail.replace("RUP.unpack 14 keysPacked) 14 tracePacked", f"RUP.unpack {W} keysPacked) {W} tracePacked")
    tail = re.sub(r"(theorem PEqualNP\.Outside\.L_meta_\d+ : ).*?( := by\n)", lambda mm: mm[1] + st + mm[2], tail, count=1, flags=re.S)
    hx = lambda ws: "[" + ", ".join(hex(w) for w in ws) + "]"
    src = head + f"def keysPacked : List Nat := {hx(pack(W, keys))}\ndef tracePacked : List Nat := {hx(pack(W, toks))}\n\nset_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem unsat" + tail
    if len(src.encode()) > 520000: print("FAIL too big", len(src.encode())); sys.exit(3)
    os.makedirs(sys.argv[2], exist_ok=True); path = os.path.join(sys.argv[2], f"L_meta_{n}.lean"); open(path, "w").write(src)
    print(f"OK {path} k=0")

if __name__ == "__main__":
    main()
