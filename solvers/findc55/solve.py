#!/usr/bin/env python3
"""solve.py <row.json> <out_dir>:
"Find a circuit of at most N gates for five-by-five table T" (wave b2e74468a5).
Statement: exists C, FanInTwo C /\\ ReadsBack 10 C /\\ C.size <= N /\\ Represents (5x5 T) C.
Fast path: ra/cgp_one (multi-threaded C++ 25-bit CGP).
Exact path: sat25.solve_k_portfolio (parallel pure-segment Kissat portfolio for k=N, N-1).
Independent 25-point verification before emitting Lean. Never fakes.
"""
import json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "vendor"))
os.environ["PATH"] = "/opt/homebrew/bin:/usr/local/bin:" + os.environ.get("PATH", "")
import sat25  # noqa: E402

OP_NAME = {0: "and", 1: "or", 2: "not", "and": "and", "or": "or", "not": "not"}


def cgp25(T: int, N: int, tlim: float):
    exe = os.path.join(HERE, "vendor", "ra", "cgp_one")
    if not os.path.exists(exe):
        return None
    nworkers = int(os.environ.get("FINDC55_THREADS", "8"))
    procs = [
        subprocess.Popen([exe, str(T), str(N), f"{max(0.5, tlim):.1f}", str(seed)],
                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        for seed in range(1, nworkers + 1)
    ]
    got = None
    deadline = time.monotonic() + tlim + 5.0
    try:
        while procs and time.monotonic() < deadline and got is None:
            for p in list(procs):
                if p.poll() is None:
                    continue
                procs.remove(p)
                out = (p.stdout.read() or "").strip()
                if p.returncode == 0 and out:
                    lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
                    if lines and lines[0].startswith("k "):
                        n = int(lines[0].split()[1])
                        op_map = {"and": 0, "or": 1, "not": 2, "0": 0, "1": 1, "2": 2}
                        if 0 < n <= N and len(lines) >= 1 + n:
                            gs = []
                            for ln in lines[1:1 + n]:
                                parts = ln.split()
                                op = op_map[parts[0]]
                                a = int(parts[1])
                                b = 0 if op == 2 else int(parts[2])
                                gs.append((op, a, b))
                            out_idx = 10 + n - 1
                            if sat25.eval_circuit(gs, out_idx) == T:
                                got = (gs, out_idx)
                                break
            if got is None and procs:
                time.sleep(0.03)
    finally:
        for p in procs:
            p.kill()
            p.wait()
    return got


def verify_25(gs, out_idx: int, T: int, N: int) -> bool:
    if not gs or len(gs) > N or out_idx != 10 + len(gs) - 1:
        return False
    for i, (op, a, b) in enumerate(gs):
        w = 10 + i
        if a < 0 or a >= w:
            return False
        if op in (0, 1) and (b < 0 or b >= w):
            return False
    return sat25.eval_circuit(gs, out_idx) == T


def main() -> int:
    raw = json.load(open(sys.argv[1]))
    row = (raw.get("gaps") or [None])[0] or raw.get("gap") or raw
    out = sys.argv[2]
    st = row["statement"].strip()
    flat = " ".join(st.split())
    m = re.search(
        r"ReadsBack 10 C ∧ C\.size ≤ (\d+) ∧ PEqualNP\.Represents\.Represents "
        r"\(fun \((?:i j|i : Fin 5\) \(j) : Fin 5\) => Nat\.testBit (\d+) \(5 \* i\.val \+ j\.val\)\) C",
        flat,
    )
    if not m or "FanInTwo C" not in flat:
        print("SKIP: not five-by-five Find-circuit statement", file=sys.stderr)
        return 2
    N, T = int(m.group(1)), int(m.group(2))
    t0 = time.time()
    cgp_t = float(os.environ.get("FINDC55_CGP_T", "4.0"))
    split_t = float(os.environ.get("FINDC55_SPLIT_T", "4.0"))
    jobs = int(os.environ.get("FINDC55_JOBS", "8"))

    got = cgp25(T, N, cgp_t)
    if got is None:
        status, gs, out_idx, _, _ = sat25.solve_k_portfolio(T, N, per_split_t=split_t, jobs=jobs)
        if status == "SAT":
            got = (gs, out_idx)
        elif status == "UNSAT" and N >= 2:
            # Try smaller k in case pure-segment exact K missed unused padding
            for k_try in range(N - 1, max(1, N - 4), -1):
                st2, gs2, oi2, _, _ = sat25.solve_k_portfolio(T, k_try, per_split_t=2.0, jobs=jobs)
                if st2 == "SAT":
                    got = (gs2, oi2)
                    break
    if got is None:
        print(f"FAIL no <= {N} gate 5x5 circuit for T={T} in {time.time()-t0:.1f}s", file=sys.stderr)
        return 3
    gs, out_idx = got
    if not verify_25(gs, out_idx, T, N):
        print("FAIL internal verification failed", file=sys.stderr)
        return 4

    mod = row["module"]
    aux = mod + "_aux"
    imports = "\n".join("import " + i for i in (row.get("imports") or ["PEqualNP.Defs"]))
    body = ", ".join(
        f"⟨.not, [{a}]⟩" if op == 2 else f"⟨.{OP_NAME[op]}, [{a}, {b}]⟩"
        for op, a, b in gs
    )
    lean = (
        f"{imports}\n\n"
        f"namespace {aux}\n\n"
        f"def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[{body}], {out_idx}⟩\n\n"
        f"end {aux}\n\n"
        f"open {aux} in\n"
        f"set_option maxRecDepth 100000 in\n"
        f"set_option maxHeartbeats 0 in\n"
        f"theorem {mod} : {st} := by\n"
        f"  refine ⟨witness, ?_, ?_, ?_, ?_⟩\n"
        f"  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]\n"
        f"  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack\n"
        f"    decide +kernel\n"
        f"  · decide +kernel\n"
        f"  · unfold PEqualNP.Represents.Represents\n"
        f"    decide +kernel\n"
    )
    os.makedirs(out, exist_ok=True)
    path = os.path.abspath(os.path.join(out, os.path.basename(row["file"])))
    open(path, "w").write(lean)
    print(f"OK {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
