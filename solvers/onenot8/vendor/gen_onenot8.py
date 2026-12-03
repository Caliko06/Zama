#!/usr/bin/env python3
"""Deterministic Lean 4 proof generator for 'At fan-in two, one NOT gate saves nothing on edges ...' (8 vertices).

Combines TheoN70's liveg C solver + onenot_core8_gen.py (Apache-2.0 engine L_meta_11525) into the
sadeghja1070 generator CLI contract:
  usage: gen_onenot8.py --json <lease.json> [--out FILE] [--timeout S]
         gen_onenot8.py --id L-meta-N --statement-file F [--out FILE] [--timeout S]
Prints one verdict line: PROOF / NO PROOF / SKIP.
"""
import argparse, itertools, json, os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.expanduser(os.environ.get("PNP_REPO", "~/pnp-claude"))
LIVEG = os.path.join(HERE, "theo", "liveg")
CORE8_GEN = os.path.join(HERE, "theo", "onenot_core8_gen.py")
TEMPLATE_11525 = os.path.join(REPO, "lean", "PEqualNP", "Outside", "L_meta_11525.lean")

STMT_RE = re.compile(
    r"∀ \(gates : List PEqualNP\.CircuitLowerBounds\.Gate\) \(o : ℕ\),.*"
    r"∀ x : Fin 8 → Bool, PEqualNP\.CircuitLowerBounds\.Circuit\.eval ⟨gates, o⟩ \(List\.ofFn x\) = "
    r"decide \(∃ i < \(\[([0-9, ]+)\] : List ℕ\)\.length / 2",
    re.S,
)


def parse_edges(stmt):
    """Return list of (u, v) pairs if stmt is an 8-vertex 'one NOT gate saves nothing' claim, else None."""
    s = stmt.strip()
    if s.startswith("¬"):
        return None
    if "GateOp.not" not in s or "Fin 8 → Bool" not in s:
        return None
    m = STMT_RE.search(s)
    if not m:
        return None
    flat = [int(v) for v in m.group(1).split(",") if v.strip()]
    if len(flat) < 2 or len(flat) % 2 != 0:
        return None
    edges = list(zip(flat[0::2], flat[1::2]))
    if any(a < 0 or a >= 8 or b < 0 or b >= 8 or a == b for a, b in edges):
        return None
    return edges


def run_liveg(n, edges, timeout=8, min_n=1, max_n=14):
    """Run compiled C liveg (mode 0, exact AND/OR) and return (size, gates, out_wire) or None."""
    estr = ",".join(f"{a}-{b}" for a, b in edges)
    try:
        r = subprocess.run(
            [LIVEG, str(n), estr, "0", "0", str(min_n), str(max_n), "23"],
            capture_output=True, text=True, timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return None
    found_n = None
    gates = []
    for line in r.stdout.splitlines():
        if line.startswith("N=") and "FOUND" in line:
            found_n = int(line.split()[0][2:])
            gates = []
        elif found_n is not None:
            mg = re.match(r"\s*w(\d+)\s*=\s*(and|or)\s*\[(\d+),\s*(\d+)\]", line)
            if mg:
                gates.append([mg.group(2), [int(mg.group(3)), int(mg.group(4))]])
    if found_n is None or len(gates) != found_n:
        return None
    return found_n, gates, n + found_n - 1


def find_deletion_order(edges, core_set):
    """Return an order of vertices outside core_set where each deleted vertex has an edge left when deleted."""
    adj = {v: set() for v in range(8)}
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    to_del = sorted(set(range(8)) - core_set)

    def dfs(rem, left):
        if not left:
            return []
        # Prefer lower-degree vertices first (e.g. leaves like v=4 with only edge (0,4))
        cands = sorted(left, key=lambda v: len(adj[v] & rem))
        for v in cands:
            if adj[v] & rem:
                sub = dfs(rem - {v}, [u for u in left if u != v])
                if sub is not None:
                    return [v] + sub
        return None

    return dfs(set(range(8)), to_del)


def core_signed_lower_ok(adj, core, c, max_calls=25000):
    """Exact mirror of onenot_core8_gen.py's Lean kernel search: returns True iff no signed circuit has < c gates."""
    k = len(core)
    pairs = list(itertools.combinations(range(k), 2))
    R = k + len(pairs)
    ALLM = (1 << R) - 1
    isE = {p: (core[p[1]] in adj[core[p[0]]]) for p in pairs}
    T = sum(1 << (k + i) for i, p in enumerate(pairs) if isE[p])
    if T == 0:
        return False
    falses = [j for j in range(R) if not (T >> j) & 1]
    ins = [(1 << j) | sum(1 << (k + i) for i, p in enumerate(pairs) if j in p) for j in range(k)]
    if len(set(ins)) != k:
        return False

    def gM(op, a, b):
        return (a & b, a | b, a ^ (a & b), b ^ (a & b))[op]

    def cov(ws):
        acc = 0
        for t in ws:
            acc |= t
        if acc & T != T:
            return False
        for p in falses:
            acc = 0
            for t in ws:
                acc |= (t ^ ALLM) if (t >> p) & 1 else t
            if acc & T != T:
                return False
        return True

    calls = [0]
    aborted = [False]

    def search(r, ws):
        calls[0] += 1
        if calls[0] > max_calls:
            aborted[0] = True
            return True  # treat budget exceeded as "not refuted"
        if r == 0:
            return ws == [T]
        if len(ws) > r + 1 or not cov(ws):
            return False
        d = sorted(set(ws))
        for a in d:
            for b in d:
                if a < b:
                    for op in range(4):
                        gg = gM(op, a, b)
                        if gg == 0 or gg == ALLM:
                            continue
                        w0 = [w for w in ws if w != a and w != b]
                        for ka in (False, True):
                            for kb in (False, True):
                                nw = [gg] + ([a] if ka else []) + ([b] if kb else []) + w0
                                if search(r - 1, nw):
                                    return True
        return False

    for s in range(c):
        calls[0] = 0
        aborted[0] = False
        if search(s, ins) or aborted[0]:
            return False
    return True


def solve_onenot8(gid, module, stmt, out_path, timeout=45):
    edges = parse_edges(stmt)
    if edges is None:
        return "SKIP", "not 8-vertex one-NOT claim"
    if not os.path.exists(TEMPLATE_11525):
        return "NO PROOF", f"missing template {TEMPLATE_11525}"

    # 1. Exact monotone AND/OR witness via C liveg (fast cap: graphs with M<=12 solve in <1s)
    res = run_liveg(8, edges, timeout=min(timeout, 8), min_n=6, max_n=13)
    if res is None:
        return "NO PROOF", "liveg failed to find AND/OR witness"
    M, gates, outw = res

    adj = {v: set() for v in range(8)}
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)

    # 2. Search induced cores of size k=3..6 (pre-filtered by C liveg so Python mirror only runs on promising cores)
    for k in (4, 5, 3, 6):
        need_c = M - 1 - (8 - k)
        if need_c <= 0:
            continue
        for S in itertools.combinations(range(8), k):
            sub_edges = [(a, b) for a, b in edges if a in S and b in S]
            if not sub_edges:
                continue
            used = set(v for e in sub_edges for v in e)
            if len(used) < k:
                continue
            idx = {v: i for i, v in enumerate(S)}
            rel_edges = [(idx[a], idx[b]) for a, b in sub_edges]
            sub_res = run_liveg(k, rel_edges, timeout=2, max_n=need_c + 2)
            if sub_res is None or sub_res[0] < need_c:
                continue
            order = find_deletion_order(edges, set(S))
            if order is None:
                continue
            if not core_signed_lower_ok(adj, list(S), need_c, max_calls=600000 if k <= 5 else 150000):
                continue
            # Try vertex orderings of core (descending degree in G[S] first, then reversed, then natural)
            deg_s = {v: sum(1 for a, b in sub_edges if a == v or b == v) for v in S}
            by_deg_desc = sorted(S, key=lambda v: (-deg_s[v], v))
            by_deg_asc = sorted(S, key=lambda v: (deg_s[v], v))
            # Also try placing highest-degree vertex first and alternating
            alt = [by_deg_desc[0]] + by_deg_asc[:-1] if len(S) >= 2 else by_deg_desc
            seen_cores = []
            for core in (by_deg_desc, alt, list(S), by_deg_asc):
                if core in seen_cores:
                    continue
                seen_cores.append(core)
                with tempfile.TemporaryDirectory() as td:
                    step_json = os.path.join(td, "step.json")
                    cfg_json = os.path.join(td, "cfg.json")
                    json.dump({"gap": {"id": gid, "module": module, "statement": stmt}}, open(step_json, "w"))
                    json.dump({
                        "step": step_json,
                        "order": order,
                        "core": core,
                        "c": need_c,
                        "gates": gates,
                        "out": outw,
                    }, open(cfg_json, "w"))
                    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
                    r = subprocess.run(
                        [sys.executable, "-I", CORE8_GEN, TEMPLATE_11525, cfg_json, out_path],
                        capture_output=True, text=True, timeout=timeout,
                    )
                    if r.returncode == 0:
                        return "PROOF", f"M={M} core={core} c={need_c}"

    return "NO PROOF", f"no fast core for M={M}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json")
    ap.add_argument("--id")
    ap.add_argument("--statement-file")
    ap.add_argument("--out")
    ap.add_argument("--timeout", type=int, default=45)
    a = ap.parse_args()

    if a.json:
        g = json.load(open(a.json))["gap"]
        gid = g["id"]
        module = g["module"]
        stmt = g["statement"]
        out = a.out or os.path.join(REPO, g["file"])
    else:
        gid = a.id
        module = "PEqualNP.Outside." + gid.replace("-", "_")
        stmt = open(a.statement_file).read().strip()
        out = a.out or os.path.join(HERE, "out", gid.replace("-", "_") + ".lean")

    verdict, detail = solve_onenot8(gid, module, stmt, out, timeout=a.timeout)
    print(f"{verdict}: {detail}")
    sys.exit(0 if verdict == "PROOF" else (2 if verdict == "SKIP" else 1))


if __name__ == "__main__":
    main()
