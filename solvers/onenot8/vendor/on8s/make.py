#!/usr/bin/env python3
"""Write a Lean proof of an 8-vertex "one NOT gate saves nothing" step from a merged proof of the
signed engine (L_meta_53012 family) with the same witness size M.

Per graph only these change (checked on the merged corpus): the namespace, the layout constants
(NN AA HX HY segsX segsY rawP TG f EF dec_f, from layout.py), the witness CC and its output wire,
the grades of the 56 vertex triples and 28 pairs (L(Z) = least monotone size of G minus Z), and
the final statement. Singleton grades (M-3), the base floor and the root cases depend on M only.

usage: make.py --id L-meta-N --edges 0-2,1-3,... --statement-file F --cc-json W --out FILE
       [--ref PATH] [--layout-from PATH]   (--layout-from: copy layout lines from a merged file)"""
import argparse, itertools, json, os, re, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
LIVEG = os.path.join(os.path.dirname(HERE), "theo", "liveg")
LAYOUT_NAMES = ["NN", "AA", "HX", "HY", "segsX", "segsY", "rawP", "TG", "f", "EF"]


def mono(edges, Z):
    """Least monotone AND/OR size of the edge function of G minus the vertices in Z (liveg, exact)."""
    E = [(a, b) for a, b in edges if not (Z >> a) & 1 and not (Z >> b) & 1]
    if not E:
        return 0
    vs = sorted(set(v for e in E for v in e))
    ix = {v: i for i, v in enumerate(vs)}
    es = ",".join("%d-%d" % (ix[a], ix[b]) for a, b in E)
    r = subprocess.run([LIVEG, str(len(vs)), es, "0", "0", "1", "13", "23"], capture_output=True, text=True, timeout=120)
    for line in r.stdout.splitlines():
        if line.startswith("N=") and "FOUND" in line:
            return int(line.split()[0][2:])
    raise RuntimeError("liveg found no circuit for Z=%d" % Z)


def grades(edges):
    zs = [sum(1 << v for v in c) for k in (2, 3) for c in itertools.combinations(range(8), k)]
    with ThreadPoolExecutor(8) as ex:
        return dict(zip(zs, ex.map(lambda z: mono(edges, z), zs)))


def def_line(text, name):
    """The whole line `def <name> ...` / `lemma <name> ...` (one line each in this engine)."""
    m = re.search(r"^(?:noncomputable )?(?:def|lemma) %s\b.*$" % re.escape(name), text, re.M)
    if not m:
        raise KeyError(name)
    return m.group(0)


def build(ref_text, ref_id, new_id, edges, statement, cc, o, layout, g):
    t = ref_text.replace(ref_id, new_id)
    if re.search(r"^lemma strong(\d+) ", t, re.M) and any(bin(int(z)).count("1") > 1 for z in re.findall(r"^lemma strong(\d+) ", t, re.M)):
        raise ValueError("reference proves a pair or triple grade by shards; not handled")
    for name, line in layout.items():
        t = t.replace(def_line(t, name), line, 1)
    t = t.replace(def_line(t, "CC"), "def CC : List PEqualNP.CircuitLowerBounds.Gate := " + cc, 1)
    t = re.sub(r"⟨CC, \d+", "⟨CC, %d" % o, t)

    def fix(m):
        z = int(m.group(2))
        return m.group(1) + m.group(2) + m.group(3) + (str(g[z]) if z in g else m.group(4))
    t = re.sub(r"(Imp \[\] )(\d+)( )(\d+)", fix, t)
    t = re.sub(r"(HasGrade 1 \()(\d+)(,)(\d+)", fix, t)
    t = re.sub(r"(\(e := \()(\d+)(,)(\d+)", fix, t)
    t = re.sub(r"(!BinarySearch\.chk \[\] \(pr G2 (\d+)\) )(\d+)( )(\d+)",
               lambda m: m.group(1) + m.group(3) + m.group(4) + str(g.get(int(m.group(3)), int(m.group(5)))), t)
    t = re.sub(r"(rejectMinimum \(Q := pr G2 )(\d+)(\) \(L := )(\d+)",
               lambda m: m.group(1) + m.group(2) + m.group(3) + str(g[int(m.group(2))] + 1 if int(m.group(2)) in g else m.group(4)), t)
    for nm in ("P3", "G3", "P2", "G2", "P1", "G1"):
        line = def_line(t, nm)
        t = t.replace(line, re.sub(r"(\()(\d+)(, )(\d+)", fix, line), 1)
    head = "theorem PEqualNP.Outside.%s : " % new_id
    i = t.rindex(head) + len(head)
    j = t.index(" := by", i)
    return t[:i] + statement + t[j:]


# ---- light shape (merged L-meta-59857 / 60271, jackpohladai): one kernel check per chunk of grades,
# one per singleton, two root cases. On the old shape (refs/L_meta_5xxxx) every pair and triple grade
# is its own lemma, each singleton is split into 19 shards, the base into 3 x 19 + 9 and the root
# into 36: 465 `decide +kernel` against 50, and 4 of 6 CI runs hit the time limit.
LIGHT = os.path.join(HERE, "refs", "light_M%d_L_meta_59857.lean")
MM = 214  # root first-move bits in the light engine (`def MM`, the same in every merged light file)


def light_cases(b):
    """Root cases: every first move with ph = 0 (chk skips the mv branch), and one move b with ph = 1
    (mFull asks for one ph = 1 case); rejectMinimum takes any full cover, so this is enough."""
    full = (1 << MM) - 1
    return [(full, 0), (1 << b, 1)]


def build_light(t, ref_id, new_id, edges, statement, cc, o, layout, g, case_bit=0):
    t = t.replace(ref_id, new_id)
    t = re.sub(r"(?:^def bigNat_\d+ : Nat := .*\n)+", lambda m: layout["bigNat"] + "\n", t, count=1, flags=re.M)
    for name in ["NN", "segsX", "segsY", "f", "EF", "dec_f", "AA", "HX", "HY", "rawP", "TG", "FPM"]:
        t = t.replace(def_line(t, name), layout[name], 1)
    t = t.replace(def_line(t, "CC"), "def CC : List PEqualNP.CircuitLowerBounds.Gate := " + cc, 1)
    t = re.sub(r"⟨CC, \d+", "⟨CC, %d" % o, t)
    pair = lambda m: "(%s, %d)" % (m.group(1), g.get(int(m.group(1)), int(m.group(2))))
    t = re.sub(r"^def (S3P_c\d|S2P_c\d|S1P_only|S1G) .*$", lambda m: re.sub(r"\((\d+), (\d+)\)", pair, m.group(0)), t, flags=re.M)
    t = re.sub(r"(Imp \[\] )(\d+) (\d+)", lambda m: "%s%s %d" % (m.group(1), m.group(2), g.get(int(m.group(2)), int(m.group(3)))), t)
    t = re.sub(r"(HasGrade 1 |e := )\((\d+), (\d+)\)", lambda m: "%s(%s, %d)" % (m.group(1), m.group(2), g.get(int(m.group(2)), int(m.group(3)))), t)
    # root cases
    cs = light_cases(case_bit)
    a, b = t.index("def caseMask_0 "), t.index("def f (")
    t = t[:a] + "".join("def caseMask_%d : Nat := 0x%x\n" % (i, m) for i, (m, _) in enumerate(cs)) + \
        "def firstCases : List (ℕ × ℕ) := [%s]\n" % ", ".join("(caseMask_%d, %d)" % (i, ph) for i, (_, ph) in enumerate(cs)) + t[b:]
    so = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
    a = t.index(so + "lemma case_0 ")
    b = t.index("lemma casesCover ")
    b -= len(so) if t[b - len(so):b] == so else 0
    t = t[:a] + "".join("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nlemma case_%d : rootCheck (caseMask_%d, %d) = true := by decide +kernel\n"
                        % (i, i, ph) for i, (_, ph) in enumerate(cs)) + t[b:]
    a = t.index("lemma allFirst ")
    b = t.index("set_option", a)
    t = t[:a] + ("lemma allFirst : ∀ p ∈ firstCases, rootCheck p = true := by\n  intro p hp\n"
                 "  simp only [firstCases, List.mem_cons, List.not_mem_nil, or_false] at hp\n  rcases hp with %s\n%s"
                 % (" | ".join(["rfl"] * len(cs)), "".join("  · exact case_%d\n" % i for i in range(len(cs))))) + t[b:]
    st = statement if statement.startswith("(") else "(" + statement + ")"
    for head, end in (("theorem onFinal : ", " := by"), ("theorem PEqualNP.Outside.%s : " % new_id, " :=")):
        i = t.rindex(head) + len(head)
        t = t[:i] + st + t[t.index(end, i):]
    return t


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--id", required=True)
    ap.add_argument("--edges", required=True)
    ap.add_argument("--statement-file", required=True)
    ap.add_argument("--cc-json", required=True, help="witness.py output: {size, o, cc}")
    ap.add_argument("--ref")
    ap.add_argument("--index", default=os.environ.get("ON8_INDEX", ""))
    ap.add_argument("--layout-from")
    ap.add_argument("--out", required=True)
    ap.add_argument("--override", default="", help="Z:L,... grades to force (after a refuted grade lemma)")
    ap.add_argument("--heavy", action="store_true", help="the old per-grade shape even when a light template exists")
    ap.add_argument("--case-bit", type=int, default=0, help="light shape: the first move checked with ph = 1")
    a = ap.parse_args()
    edges = [tuple(int(v) for v in e.split("-")) for e in a.edges.split(",")]
    w = json.load(open(a.cc_json))
    M = w["size"]
    ref = a.ref
    light = not a.ref and not a.heavy and os.path.exists(LIGHT % M)
    if light:
        ref = LIGHT % M
    if not ref:
        ents = [e for e in json.load(open(a.index)) if e["M"] == M]
        if not ents:
            sys.exit("NO PROOF: no merged signed proof with M=%d" % M)
        ref = ents[0]["path"]
        if not os.path.isabs(ref): ref = os.path.join(HERE, ref)
    ref_text = open(ref).read()
    ref_id = re.search(r"^namespace PEqualNP\.Outside\.(\w+)", ref_text, re.M).group(1) if light else os.path.basename(ref)[:-5]
    new_id = a.id.replace("-", "_")
    if light:
        sys.path.insert(0, HERE)
        import layout as L
        layout = L.layout(edges, engine="big64")
    elif a.layout_from:
        src = open(a.layout_from).read()
        layout = {n: def_line(src, n).replace(os.path.basename(a.layout_from)[:-5], new_id) for n in LAYOUT_NAMES + ["dec_f"]}
    else:
        sys.path.insert(0, HERE)
        import layout as L
        layout = L.layout(edges)
    g = grades(edges)
    for v in range(8):  # singleton grade: min(monotone size of G - v, M - 3), as in every merged file
        try:
            g[1 << v] = min(mono(edges, 1 << v), M - 3)
        except RuntimeError:  # liveg stops at 13 gates: the size is at least M - 3 then
            g[1 << v] = M - 3
    # cap each singleton grade by the largest grade a merged file proved for the same class of G - v
    # (a grade above the true one-NOT size makes the kernel search exhaustively before failing)
    import fleetgrades
    db = json.load(open(os.path.join(HERE, "refs", "fleetgrades.json")))
    capped = []
    for v in range(8):
        obs = db.get(fleetgrades.canon(fleetgrades.minus(edges, v)), [])
        if obs and max(l for l, _, _ in obs) < g[1 << v]:
            capped.append("v%d %d->%d" % (v, g[1 << v], max(l for l, _, _ in obs)))
            g[1 << v] = max(l for l, _, _ in obs)
    nodata = [v for v in range(8) if not db.get(fleetgrades.canon(fleetgrades.minus(edges, v)))]
    print("singleton grades %s; capped by fleet: %s; no fleet data for %s"
          % ([g[1 << v] for v in range(8)], capped or "none", nodata or "none"), file=sys.stderr)
    for kv in filter(None, a.override.split(",")):
        z, l = kv.split(":")
        g[int(z)] = int(l)
    st = open(a.statement_file).read().strip()
    if light:
        open(a.out, "w").write(build_light(ref_text, ref_id, new_id, edges, st, w["cc"], w["o"], layout, g, a.case_bit))
    else:
        open(a.out, "w").write(build(ref_text, ref_id, new_id, edges, st, w["cc"], w["o"], layout, g))
    print("WROTE %s (M=%d, ref %s, pair/triple grades %s)" % (a.out, M, ref_id, sorted(set(g.values()))))


if __name__ == "__main__":
    main()
