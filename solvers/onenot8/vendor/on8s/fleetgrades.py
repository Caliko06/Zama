#!/usr/bin/env python3
"""Singleton grades the fleet's merged files use, indexed by the isomorphism class of G minus v.
Each merged grade passed the kernel, so it is a valid value for every graph G' - v' in that class.
usage: fleetgrades.py build <corpus index.json> <out.json> | fleetgrades.py query <db.json> "0-2,1-3,..." """
import itertools, json, re, sys

def canon(edges):
    """Canonical form of a small graph (isolated vertices dropped): least sorted edge list over
    the relabelings that keep the (degree, neighbour degrees) order."""
    vs = sorted({v for e in edges for v in e})
    adj = {v: set() for v in vs}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    key = {v: (len(adj[v]), tuple(sorted(len(adj[u]) for u in adj[v]))) for v in vs}
    groups = [sorted(g) for _, g in itertools.groupby(sorted(vs, key=key.get), key=key.get)]
    best = None
    for combo in itertools.product(*(itertools.permutations(g) for g in groups)):
        order = [v for part in combo for v in part]
        ix = {v: i for i, v in enumerate(order)}
        f = tuple(sorted(tuple(sorted((ix[a], ix[b]))) for a, b in edges))
        if best is None or f < best: best = f
    return json.dumps(best)

def minus(edges, v): return [(a, b) for a, b in edges if v not in (a, b)]

if __name__ == "__main__" and sys.argv[1] == "build":
    db = {}
    for e in json.load(open(sys.argv[2])):
        if not e.get("M"): continue
        t = open(e["path"]).read()
        m = re.search(r"^def P1 : List \(ℕ × ℕ\) := \[(.*?)\]", t, re.M)
        if not m: continue
        P1 = {int(z): int(l) for z, l in re.findall(r"\((\d+), (\d+)\)", m.group(1))}
        E = [tuple(map(int, x.split("-"))) for x in e["edges"].split(",")] if isinstance(e["edges"], str) else [tuple(x) for x in e["edges"]]
        for v in range(8):
            if (1 << v) in P1:
                c = canon(minus(E, v)); db.setdefault(c, []).append((P1[1 << v], e["M"], e["id"]))
    json.dump(db, open(sys.argv[3], "w")); print("classes", len(db), "observations", sum(map(len, db.values())))
elif __name__ == "__main__":
    db = json.load(open(sys.argv[2])); E = [tuple(map(int, x.split("-"))) for x in sys.argv[3].split(",")]
    out = {}
    for v in range(8):
        obs = db.get(canon(minus(E, v)), [])
        out[v] = max(l for l, _, _ in obs) if obs else None
        print("v%d fleet max %s  (n=%d) %s" % (v, out[v], len(obs), sorted(set(l for l, _, _ in obs))))
