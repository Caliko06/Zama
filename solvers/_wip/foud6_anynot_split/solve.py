#!/usr/bin/env python3
"""foud6val_cert.py <row.json> <out_dir>: Unified high-value 6x6 VALUE solver for foud6_anynot, foud6 (1-NOT), and foud6_2not.
Combines:
  1. Instant LB/UB lookup from ~/pnp-work2/.pnp/race/cert6/{anynot,one}_<T>.json (191+ precomputed K=13 DAGs!).
  2. Multi-threaded 2-gate meet-in-the-middle CGP (`ra/cgp6_anynot` / `ra/cgp6_1not` / `ra/cgp6_notcap`) for k=14..16 witnesses.
  3. Fallback to `foud6splitgen.py` (multi-lane rootFree_split cascade, now unlocked for K=13..18!) when cert6 lacks LB or K>=14 is needed.
  4. Lint-clean chunked Lean emission (`FOUD6_CHUNK=2000`, `set_option ... in` per decl, <512 KiB).
Contract: prints `OK <lean_path> k=<k>` and exits 0; exits non-zero on miss (never fakes).
"""
import json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import foud6gen, foud6lb

RA = os.path.join(HERE, "ra")
CERT6 = os.environ.get("CERT6_DIR", os.path.expanduser("~/pnp-work2/.pnp/race/cert6"))
FULL = (1 << 36) - 1
INP = [0x3F << (6 * i) for i in range(6)] + [0x41041041 << j for j in range(6)]
OPTS = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
PN_DEF = """
theorem pn (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ))
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (h : runNode M target ngoal m60 guard binit K lanes = true) : SubRefute M K := prove_node hL h
"""
PN_ARGS = re.compile(
    r"prove_node \(M:=(\d+)\) \(target:=(\d+)\) \(ngoal:=(\d+)\) \(m60:=(\w+)\) "
    r"\(guard:=(\d+)\) \(binit:=(\d+)\) \(K:=(\d+)\) \(lanes:="
)


def eval36(gates, out_wire):
    if out_wire < 0 or out_wire >= 12 + len(gates):
        return -1, 999
    w = list(INP)
    nots = 0
    for i, (op, a, b) in enumerate(gates):
        if a < 0 or a >= 12 + i:
            return -1, 999
        if op == 2:
            nots += 1
            w.append((~w[a]) & FULL)
        elif op == 0:
            if b < 0 or b >= 12 + i:
                return -1, 999
            w.append(w[a] & w[b])
        elif op == 1:
            if b < 0 or b >= 12 + i:
                return -1, 999
            w.append(w[a] | w[b])
        else:
            return -1, 999
    return w[out_wire], nots


def compact_lint_safe(src: str) -> str:
    """Shorten prove_node calls via positional `pn` while keeping `set_option ... in` per decl (100% zama/pnp_lint clean)."""
    i = src.index(OPTS)
    head, body = src[:i], src[i:]
    body = PN_ARGS.sub(lambda m: "pn " + " ".join(m.groups()) + " (", body)
    return head + PN_DEF + "\n" + body


def load_cert_lb_ub(T: int, max_not: int):
    lb_data = None
    best_wit = None  # (k, gates, out_wire)
    prefs = ("anynot", "one") if max_not == 0 else (("one", "anynot") if max_not == 1 else ("anynot", "one"))
    for pref in prefs:
        fp = os.path.join(CERT6, f"{pref}_{T}.json")
        if not os.path.exists(fp):
            continue
        try:
            d = json.load(open(fp))
        except Exception:
            continue
        # Extract LB DAG (anynot LB is valid for ALL max_not >= 0; one LB is valid ONLY if max_not == 1!)
        if pref == "anynot" or max_not == 1:
            cand_lb = d.get("lb") if isinstance(d.get("lb"), dict) and "dag" in d.get("lb", {}) else (d if "dag" in d else None)
            if cand_lb and int(cand_lb.get("K", -1)) > (int(lb_data["K"]) if lb_data else -1):
                lb_data = dict(cand_lb)
                lb_data["ok"] = True
        # Extract UB witness
        for raw_g, ow in [
            (d.get("gates"), d.get("out_wire")),
            (d.get("ub", {}).get("gates") if isinstance(d.get("ub"), dict) else None,
             d.get("ub", {}).get("out") if isinstance(d.get("ub"), dict) else None),
        ]:
            if not raw_g:
                continue
            gs = []
            op_map = {"and": 0, "or": 1, "not": 2, 0: 0, 1: 1, 2: 2}
            for g in raw_g:
                op = op_map[g[0]]
                gs.append([op, int(g[1]), -1 if op == 2 else int(g[2])])
            out_w = int(ow) if ow is not None else (11 + len(gs))
            val, nots = eval36(gs, out_w)
            if val == T and (max_not == 0 or nots <= max_not):
                if best_wit is None or len(gs) < best_wit[0]:
                    best_wit = (len(gs), gs, out_w)
    return lb_data, best_wit


def search_witness(T: int, k_want: int, max_not: int, secs: float):
    threads = os.environ.get("FOUD6_CGP_THREADS", "8")
    if max_not == 0:
        exe = os.path.join(RA, "cgp6_anynot")
        for seed in (1, 7):
            s_each = max(1.0, secs / 2.0) if secs >= 3.0 else max(1.0, secs)
            p = subprocess.run([exe, str(T), str(k_want), f"{s_each:.1f}", threads, str(seed)],
                               capture_output=True, text=True, timeout=int(s_each) + 10)
            if p.returncode == 0 and p.stdout.strip():
                toks = p.stdout.strip().split()
                n = int(toks[0])
                gs = [[int(toks[1 + 3 * i]), int(toks[2 + 3 * i]), int(toks[3 + 3 * i])] for i in range(n)]
                val, _ = eval36(gs, 11 + n)
                if val == T and n <= k_want:
                    return n, gs, 11 + n
            if secs < 3.0:
                break
    elif max_not == 1:
        exe = os.path.join(RA, "cgp6_1not")
        p = subprocess.run([exe, str(T), str(k_want), f"{max(1.0, secs):.1f}"],
                           capture_output=True, text=True, timeout=int(secs) + 10)
        if p.returncode == 0 and p.stdout.strip():
            op_m = {"and": 0, "or": 1, "not": 2}
            gs, ow = [], None
            for ln in p.stdout.splitlines():
                ps = ln.split()
                if not ps or ps[0] == "OK":
                    continue
                if ps[0] == "OUT":
                    ow = int(ps[1])
                elif ps[0] in op_m:
                    op = op_m[ps[0]]
                    gs.append([op, int(ps[1]), -1 if op == 2 else int(ps[2])])
            if ow is None:
                ow = 11 + len(gs)
            val, nots = eval36(gs, ow)
            if val == T and nots <= 1 and len(gs) <= k_want:
                return len(gs), gs, ow
    else:
        exe = os.path.join(RA, "cgp6_notcap")
        p = subprocess.run([exe, str(T), str(k_want), str(max_not), str(max(1, int(secs))), threads],
                           capture_output=True, text=True, timeout=int(secs) + 10)
        if p.returncode == 0 and p.stdout.strip():
            toks = p.stdout.strip().split()
            if toks[0].isdigit():
                n = int(toks[0])
                gs = [[int(toks[1 + 3 * i]), int(toks[2 + 3 * i]), int(toks[3 + 3 * i])] for i in range(n)]
                val, nots = eval36(gs, 11 + n)
                if val == T and nots <= max_not and n <= k_want:
                    return n, gs, 11 + n
    return None


def main():
    if len(sys.argv) < 3:
        sys.exit(2)
    t0 = time.time()
    budget = float(os.environ.get("FOUD6VAL_BUDGET", "28"))
    row_path, out_dir = sys.argv[1], sys.argv[2]
    os.makedirs(out_dir, exist_ok=True)
    raw = json.load(open(row_path))
    uid0, T, vmax, max_not = foud6gen.extract_T_and_hint(raw)

    lb_data, wit = load_cert_lb_ub(T, max_not)
    lb_K = int(lb_data["K"]) if lb_data else -1

    # Case A: cert6 has LB K (e.g. K=13 -> k >= 14), try finding matching witness k = K + 1!
    if lb_data and lb_K >= 10:
        k_target = lb_K + 1
        if wit is None or wit[0] > k_target:
             found = search_witness(T, k_target, max_not, min(10.0, budget * 0.45))
             if found:
                 wit = found
        if wit and wit[0] == k_target:
            k = k_target
            data = dict(lb_data)
            data.update(ok=True, k=k, K=lb_K, gates=wit[1], out_wire=wit[2])
            num = re.sub(r"^L-", "", uid0).replace("-", "_")
            uid = f"V_{num}__k{k}"
            src = foud6gen.emit_lean(uid, T, data, max_not=max_not)
            # Inject synthetic fixed-stride kids `[1]*160` for any >4000-node root lacking `kids` in cert6,
            # forcing `foud6lb.split_heavy` to expand 1 level via `expand_refute` into <=20-kid chunks (<1.5 GB RAM, 0s overhead)!
            for nd in data["dag"]:
                if "roots" in nd and int(nd.get("K", 0)) >= 3:
                    existing_k = {int(j) for j, _ in nd.get("kids", [])}
                    extra_k = [[j, [100] * 160] for j, rc in enumerate(nd["roots"]) if int(rc) > 4000 and j not in existing_k]
                    if extra_k:
                        nd["kids"] = list(nd.get("kids", [])) + extra_k
            if any("roots" in nd for nd in data["dag"]):
                src, nsplit, worst = foud6lb.split_heavy(src, T, data)
            else:
                nsplit, worst = 0, max((int(nd.get("nodes", 0)) for nd in data["dag"]), default=0)
            src = compact_lint_safe(src)
            if len(src.encode()) >= 500000:
                src = compact_lint_safe(src)
            if len(src.encode()) < 524288:
                out_path = os.path.join(out_dir, f"{uid}.lean")
                open(out_path, "w").write(src)
                # Cache newly discovered witness back into cert6!
                pref = "anynot" if max_not == 0 else ("one" if max_not == 1 else None)
                if pref and os.path.isdir(CERT6):
                    cf = os.path.join(CERT6, f"{pref}_{T}.json")
                    try:
                        cd = json.load(open(cf)) if os.path.exists(cf) else {"T": T, "class": pref}
                        cd["k"] = k; cd["gates"] = wit[1]; cd["out_wire"] = wit[2]
                        json.dump(cd, open(cf, "w"))
                    except Exception:
                        pass
                print(f"OK {out_path} k={k} src=cert6+cgp split={nsplit} worst={worst} dt={time.time()-t0:.2f}s")
                return

    # Case B: If we have (or can find in 3s) a k=14 witness, try ra/foud6 FOUD6_LB=14 + split_heavy first!
    if wit is None:
        wit = search_witness(T, 14, max_not, min(3.5, budget * 0.2))
    if wit and wit[0] <= 14:
        k = wit[0]
        rem_lb = max(5.0, min(18.0, (budget - (time.time() - t0)) * 0.65))
        p_lb = subprocess.run(
            [foud6gen.BIN, str(T), str(k), f"{rem_lb:.1f}", str(max_not)],
            capture_output=True, text=True, timeout=int(rem_lb) + 15,
            env={**os.environ, "FOUD6_LB": str(k)},
        )
        try:
            d_lb = json.loads(p_lb.stdout.strip())
        except Exception:
            d_lb = {}
        if p_lb.returncode == 0 and d_lb.get("ok") and int(d_lb.get("K", 0)) >= k - 1:
            d_lb.update(ok=True, k=k, K=k - 1, gates=wit[1], out_wire=wit[2])
            num = re.sub(r"^L-", "", uid0).replace("-", "_")
            uid = f"V_{num}__k{k}"
            src = foud6gen.emit_lean(uid, T, d_lb, max_not=max_not)
            src, nsplit, worst = foud6lb.split_heavy(src, T, d_lb)
            if len(src.encode()) >= 500000:
                src = compact_lint_safe(src)
            if len(src.encode()) < 524288:
                out_path = os.path.join(out_dir, f"{uid}.lean")
                open(out_path, "w").write(src)
                print(f"OK {out_path} k={k} src=foud6lb+cgp split={nsplit} worst={worst} dt={time.time()-t0:.2f}s")
                return

    # Case C: Delegate to multi-lane foud6splitgen (unlocked K<=30, handles K=13, 14, 15)!
    rem = max(6.0, budget - (time.time() - t0))
    p = subprocess.run(
        [sys.executable, os.path.join(HERE, "foud6splitgen.py"), row_path, out_dir],
        env={**os.environ, "FOUD6SPLIT_BUDGET": f"{rem:.1f}"},
        capture_output=True, text=True, timeout=int(rem) + 20,
    )
    if p.returncode == 0 and p.stdout.startswith("OK "):
        print(p.stdout.strip())
        return
    print(p.stderr.strip()[-300:], file=sys.stderr)
    sys.exit(1)


if __name__ == "__main__":
    main()
