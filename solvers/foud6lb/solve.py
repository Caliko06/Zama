#!/usr/bin/env python3
"""foud6lb.py <row.json> <out_dir>: wave e20cca7e43 (2026-12-03), "Prove a L-gate lower bound for six-by-six table T
with unrestricted NOT gates":  ∀ C, FanInTwo C → ReadsBack 12 C → Represents T C → L ≤ C.size, and the twin with
`notCount C ≤ N →` before Represents (engine max_not = N; the certificate ignores the NOT bound, as in foud6gen).

Same engine and certificate as foud6gen, in ra/foud6's lower-bound-only mode (FOUD6_LB=L): a DAG
proving no circuit of size <= L-1 exists (refute_core), no witness search. Prints `OK <path> k=0`.

Kernel memory grows with the search a single `decide +kernel` replays (L-meta-133889: one 30486-node check went past
lean-guard's 7000 MB cap). A DAG node costing more than FOUD6_CHUNK search nodes (default 2000) is proved from its
`checkNode` plus root chunks `((R.drop s).take c).all F`, one declaration each; a root over the budget is expanded
one level (`expand_refute`) and its kids chunked the same way. The engine reports per-root and per-kid costs.
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from foud6gen import BIN, build_node_lean, emit_lean  # noqa: E402

ST = re.compile(r"ReadsBack 12 C →\s*(?:PEqualNP\.NotBracket\.notCount C ≤ (\d+) →\s*)?PEqualNP\.Represents\.Represents \(fun \(i j : Fin 6\) => Nat\.testBit (\d+) "
                r"\(6 \* i\.val \+ j\.val\)\) C →\s*(\d+) ≤ C\.size\)?\s*$")
CHUNK = int(os.environ.get("FOUD6_CHUNK", "2000"))
SPLIT_HELPER = """
def rootsOf (M target m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : List St :=
  ((mkInpw M target lanes).sublists.filter (okRoot m60 guard binit K)).map
    (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))

theorem prove_node_split {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hc : checkNode M target ngoal m60 guard binit K lanes (mkInpw M target lanes) = true)
    (hr : (rootsOf M target m60 guard binit K lanes).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) : SubRefute M K :=
  prove_node hL (by unfold runNode; simp only [Bool.and_eq_true]; exact ⟨hc, hr⟩)
"""
NODE = re.compile(r"lemma (\w+) : SubRefute (\S+) (\d+) :=\n  prove_node \(M:=(\d+)\) \(target:=(\d+)\) \(ngoal:=(\d+)\) "
                  r"\(m60:=(\w+)\) \(guard:=(\d+)\) \(binit:=(\d+)\) \(K:=(\d+)\) \(lanes:=(\[[^\]]*\])\) (.*) \(by decide \+kernel\)$", re.S)
OPTS = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"


def chunks(costs: list[int], heavy: frozenset = frozenset()) -> list[tuple[int, int]]:
    """Contiguous (start, count) ranges costing <= CHUNK search nodes when possible; indices in `heavy` stand alone."""
    out, s, acc = [], 0, 0
    for i, c in enumerate(costs):
        if i > s and (acc + c > CHUNK or i in heavy or i - 1 in heavy):
            out.append((s, i - s)); s, acc = i, 0
        acc += c
    out.append((s, len(costs) - s))
    return out


def chain(lst: str, f: str, ch: list[tuple[int, int]], lemma) -> tuple[list[str], str]:
    """Lemmas proving `lst.all f = true` from contiguous chunks; lemma(j, stmt) -> declaration text (or proof term)."""
    decls, n = [], len(ch)
    for j, (st, c) in enumerate(ch):
        stmt = (f"{lst}.all {f}" if n == 1 else f"({lst}.take {c}).all {f}" if j == 0 else
                f"({lst}.drop {st}).all {f}" if j == n - 1 else f"(({lst}.drop {st}).take {c}).all {f}")
        decls.append(lemma(j, stmt + " = true"))
    proof = "_c%d" % (n - 1)
    for j in range(n - 2, -1, -1):
        st, c = ch[j]
        proof = (f"(all_first {lst} {f} {c} _c0 {proof})" if j == 0 else f"(all_next {lst} {f} {st} {c} _c{j} {proof})")
    return decls, proof


def split_node(text: str, roots: list[int], kids: dict) -> tuple[str, int]:
    name, mexpr, K, M, tg, ng, m60, gd, bi, K2, lanes, ball = NODE.fullmatch(text[len(OPTS):]).groups()
    k = int(K)
    big = frozenset(j for j, c in enumerate(roots) if c > CHUNK and j in kids and k >= 3)
    R, Fn, G = f"{name}_R", f"{name}_F", f"{name}_G"
    out = [f"def {R} : List St := rootsOf {M} {tg} {m60} {gd} {bi} {K} {lanes}",
           f"def {Fn} : St → Bool := fun s => !noptF {M} {tg} {ng} {m60} {gd} {K} s.ls s.pz s.ws"]
    if big:
        out.append(f"def {G} : St → Bool := fun s => !noptF {M} {tg} {ng} {m60} {gd} {k - 1} s.ls s.pz s.ws")
    out.append(OPTS + f"lemma {name}_c : checkNode {M} {tg} {ng} {m60} {gd} {bi} {K} {lanes} (mkInpw {M} {tg} {lanes}) = true := "
               "by decide +kernel")
    ch, worst = chunks(roots, big), 0
    if ch[-1][0] in big:                       # last chunk must read `(R.drop s).all`: add the empty tail
        ch.append((len(roots), 0))
    root_decls = []

    def root_lemma(j, stmt):
        st, c = ch[j]
        nm = f"{name}_r{j}"
        if st not in big or c != 1:
            nonlocal worst
            worst = max(worst, sum(roots[st:st + c]))
            return OPTS + f"lemma {nm} : {stmt} := by decide +kernel"
        one, KL = f"(({R}.drop {st}).take 1)", f"{name}_KL{st}"
        kc = kids[st]
        kch = chunks(kc)
        worst = max([worst] + [sum(kc[a:a + b]) for a, b in kch])
        kd, kproof = chain(KL, G, kch, lambda i, s2: OPTS + f"lemma {nm}_k{i} : {s2} := by decide +kernel")
        kproof = kproof.replace("_c", f"{nm}_k")
        return "\n".join([
            OPTS + f"lemma {nm}_g : {one}.all (fun s => !isGoalW {tg} s.ws) = true := by decide +kernel",
            f"def {KL} : List St := {one}.flatMap (kidsL {M} {m60} {gd} {k - 1})", *kd,
            f"lemma {nm} : {stmt} :=\n  expand_refute {M} {tg} {ng} {m60} {gd} {k - 3} {one} {nm}_g {kproof}"])
    rd, rproof = chain(R, Fn, ch, root_lemma)
    rproof = rproof.replace("_c", f"{name}_r")
    out += rd
    out.append(f"lemma {name} : SubRefute {mexpr} {K} :=\n  prove_node_split (M:={M}) (target:={tg}) (ngoal:={ng}) (m60:={m60}) "
               f"(guard:={gd}) (binit:={bi}) (K:={K}) (lanes:={lanes}) {ball} {name}_c {rproof}")
    return "\n".join(out), worst


def split_heavy(lean: str, T: int, data: dict) -> tuple[str, int, int]:
    dag, masks, n, worst = data["dag"], [int(nd["M"]) for nd in data["dag"]], 0, 0
    for i, nd in enumerate(dag):
        if int(nd["nodes"]) <= CHUNK or len(nd.get("roots", [])) < 2 and not nd.get("kids"):
            worst = max(worst, int(nd["nodes"]))
            continue
        text = build_node_lean(i, T, int(nd["M"]), int(nd["K"]), [(int(c), int(lb)) for c, lb in nd["lanes"]],
                               masks, is_last=(i == len(dag) - 1))
        assert lean.count(text) == 1, f"node {i} text not found"
        new, w = split_node(text, [int(r) for r in nd["roots"]], {int(j): [int(x) for x in kc] for j, kc in nd.get("kids", [])})
        lean, n, worst = lean.replace(text, new), n + 1, max(worst, w)
    if n:
        anchor = "  exact prove_submat h.1 hL h.2\n"
        lean = lean.replace(anchor, anchor + SPLIT_HELPER, 1)
    return lean, n, worst


def main() -> int:
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        uid = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next(g for g in row["gaps"] if not uid or g["id"] == uid[1])
    st = " ".join(row["statement"].split())
    m = ST.search(st)
    if not m or not st.startswith("(∀ C"):
        print("SKIP: not a six-by-six lower bound", file=sys.stderr); return 2
    N, T, L = int(m[1] or 0), int(m[2]), int(m[3])   # N: notCount bound, 0 = unrestricted NOTs
    budget = os.environ.get("FOUD6_BUDGET", "28")
    p = subprocess.run([BIN, str(T), str(L), budget, str(N)], capture_output=True, text=True,
                       timeout=int(float(budget)) + 15, env={**os.environ, "FOUD6_LB": str(L)})
    try:
        data = json.loads(p.stdout.strip())
    except ValueError:
        data = {}
    if p.returncode != 0 or not data.get("ok"):
        print("FAIL foud6", p.stdout[-200:], p.stderr[-200:], file=sys.stderr); return 3
    if int(data["K"]) < L - 1:
        print(f"FAIL refutation reaches only size <= {data['K']}", file=sys.stderr); return 4
    name = row["module"].rsplit(".", 1)[1]
    lean, nsplit, worst = split_heavy(emit_lean(name, T, data, max_not=N), T, data)
    lean = lean[:lean.index("\nsection Wit")] + f"\nend PEqualNP.Outside.{name}_aux"   # no witness: lower bound only
    imports = "".join(f"import {i}\n" for i in row["imports"])
    lean = re.sub(r"\A(?:import [^\n]*\n)+", imports, lean)
    lean += (f"\n\ntheorem {row['module']} : {row['statement'].strip()} := by\n"
             f"  intro C hf _ {'_ ' if N else ''}hr\n"
             f"  by_contra hlt\n"
             f"  exact PEqualNP.Outside.{name}_aux.refute_core C\n"
             f"    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)\n"
             f"    (by omega) hr\n")
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, os.path.basename(row["file"]))
    open(path, "w").write(lean)
    print(f"OK {path} k=0 nodes={data.get('search_nodes')} split={nsplit} max_decl={worst}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
