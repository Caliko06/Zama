#!/usr/bin/env python3
"""Self-contained value6 solver: 6-input exact AND/OR/NOT fan-in-2 circuit size (HasCircuitSize 6).

Three-stage deterministic LB-first cascade (zero external SAT/repo dependencies):
  1. LowU + Markov-1/2 LB-first (`lowu_gen.c`, 0.01-0.08s) + multi-threaded `cgp6_fast.cpp`
     directly at K = k_lb -> emits Lean 4 proof from `ref/lowu_engine.lean` (handles k=1..14).
  2. ExactFront chunked-BFS certifier (`v6front.cpp`, k=12..14, capped at 600 states) +
     `cgp6_fast` -> emits Lean 4 proof from `ref/v6front_head.lean`.
  3. Fallback: `cgp6.c` UB descent + `gen10_dev.py` slice-cut kernel certificate (handles
     monotone markov=0 functions and k<=10 edge cases).

Prints `OK <path> k=<k>` per Zama SolverRegistry contract.
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CGP_BIN = HERE / "cgp6"
CGP_SRC = HERE / "cgp6.c"
CGPF_BIN = HERE / "cgp6_fast"
CGPF_SRC = HERE / "cgp6_fast.cpp"
LOWU_BIN = HERE / "lowu_gen"
LOWU_SRC = HERE / "lowu_gen.c"
V6F_BIN = HERE / "v6front"
V6F_SRC = HERE / "v6front.cpp"
GEN10 = HERE / "gen10_dev.py"
ENGINE = HERE / "ref" / "lowu_engine.lean"
V6F_TMPL = HERE / "ref" / "v6front_head.lean"

T0 = time.monotonic()


def log(msg: str) -> None:
    print(f"[value6 {time.monotonic() - T0:5.1f}s] {msg}", file=sys.stderr, flush=True)


def _ensure_bin(src: Path, dst: Path, compiler: list[str]) -> Path | None:
    if not src.is_file():
        return None
    if not dst.is_file() or dst.stat().st_mtime < src.stat().st_mtime:
        tmp = HERE / f".{dst.name}.{os.getpid()}.tmp"
        subprocess.check_call([*compiler, str(src), "-o", str(tmp)])
        os.replace(tmp, dst)
    return dst


def ensure_cgp() -> Path | None:
    return _ensure_bin(CGP_SRC, CGP_BIN, ["cc", "-O3"])


def ensure_cgp_fast() -> Path | None:
    return _ensure_bin(CGPF_SRC, CGPF_BIN, ["c++", "-O3", "-std=c++17", "-pthread"])


def ensure_lowu() -> Path | None:
    return _ensure_bin(LOWU_SRC, LOWU_BIN, ["cc", "-O3"])


def ensure_v6front() -> Path | None:
    return _ensure_bin(V6F_SRC, V6F_BIN, ["c++", "-O3", "-std=c++17"])


def extract_unit_and_table(row: dict, row_path: str) -> tuple[str, int, int]:
    if isinstance(row.get("gaps"), list) and row["gaps"]:
        m = re.search(r"(L-meta-\d+)", os.path.basename(row_path))
        inner = next((g for g in row["gaps"] if m and g.get("id") == m.group(1)), row["gaps"][0])
    else:
        inner = row
    uid = str(inner.get("id") or row.get("id") or "")
    m_n = re.search(r"(\d+)$", uid)
    num = m_n.group(1) if m_n else "0"
    blob = " ".join(str(inner.get(k) or "") for k in ("title", "statement", "template"))
    m_t = re.search(r"table\s+(\d+)", blob) or re.search(r"\((\d+)\s*:\s*ℕ\)\.testBit", blob)
    if not m_t:
        raise ValueError(f"Could not extract 6-input truth table from row {uid}")
    vmax = int(inner.get("value_max") or 14)
    return num, int(m_t.group(1)), vmax


def eval6(gates: list[list[int]]) -> int:
    vals = [sum(((p >> i) & 1) << p for p in range(64)) for i in range(6)]
    full = (1 << 64) - 1
    for o, a, b in gates:
        if o == 0:
            vals.append(vals[a] & vals[b])
        elif o == 1:
            vals.append(vals[a] | vals[b])
        else:
            vals.append((~vals[a]) & full)
    return vals[-1]


def find_markov(T: int) -> tuple[int, tuple[int, ...]]:
    ones = [p for p in range(64) if (T >> p) & 1]
    zeros = [p for p in range(64) if not ((T >> p) & 1)]
    for p0 in ones:
        for p1 in zeros:
            if (p0 & p1) != p0:
                continue
            for p2 in ones:
                if (p1 & p2) != p1:
                    continue
                for p3 in zeros:
                    if (p2 & p3) == p2:
                        return 2, (p0, p1, p2, p3)
    for p0 in ones:
        for p1 in zeros:
            if (p0 & p1) == p0:
                return 1, (p0, p1)
    return 0, ()


def rf_sub_proof(rf_idx: list[int], prefix: str = "rf_f_") -> str:
    if not rf_idx:
        return "trivial"
    s = "trivial"
    for idx in reversed(rf_idx):
        s = f"⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, {prefix}{idx}⟩, {s}⟩"
    return s


def fmt_node(name: str, nd: dict, prefix: str = "rf_f_") -> list[str]:
    Z = nd["Z"]
    L = nd["L"]
    k = nd["k"]
    flip = "true" if nd["flip"] else "false"
    mask = nd["mask"]
    pts = nd["pts"]
    rf_idx = nd["rf_idx"]
    rfZ = nd["rfZ"]
    rfL = nd["rfL"]
    out = [
        f"def {name}_pts : List Nat := [{', '.join(map(str, pts))}]",
        f"def {name}_Z : List Nat := [{', '.join(map(str, rfZ))}]",
        f"def {name}_L : List Nat := [{', '.join(map(str, rfL))}]",
    ]
    sub_p = rf_sub_proof(rf_idx, prefix)
    if nd.get("use_trace"):
        mpts = [1 << p for p in pts]
        tr = nd.get("tr", [])
        out.append(f"def {name}_mpts : List Nat := [{', '.join(map(str, mpts))}]")
        out.append(f"def {name}_tr : List Nat := [{', '.join(map(str, tr))}]")
        out.append("set_option maxHeartbeats 0 in")
        out.append("set_option maxRecDepth 262144 in")
        out.append(f"theorem {name} : LowU true {Z} tabT {L} :=")
        out.append(
            f"  prove_lowU_T true {flip} {Z} tabT {mask} {name}_pts {name}_mpts {name}_Z {name}_L {k} {name}_tr"
        )
        out.append("    (by decide +kernel)")
        out.append("    (by decide +kernel)")
        out.append(f"    {sub_p}")
        out.append("    (by decide +kernel)")
    else:
        out.append("set_option maxHeartbeats 0 in")
        out.append("set_option maxRecDepth 262144 in")
        out.append(f"theorem {name} : LowU true {Z} tabT {L} :=")
        out.append(
            f"  prove_lowU true {flip} {Z} tabT {mask} {name}_pts {name}_Z {name}_L {k}"
        )
        out.append("    (by decide +kernel)")
        out.append(f"    {sub_p}")
        out.append("    (by decide +kernel)")
    return out


def emit_lowu_lean(num: str, T: int, V: int, gates: list[list[int]], nlb: int, ch: tuple[int, ...], cert: dict) -> str:
    mod = f"V_meta_{num}__k{V}"
    engine = ENGINE.read_text(encoding="utf-8").replace("@@MOD@@", mod).replace("@@TAB@@", str(T))
    wit_pairs = ", ".join(f"({op}, {a}, {0 if op == 2 else b})" for op, a, b in gates)
    out_wire = 6 + len(gates) - 1

    nodes = cert["nodes"]
    for nd in nodes:
        nd["rfZ"] = [nodes[i]["Z"] for i in nd["rf_idx"]]
        nd["rfL"] = [nodes[i]["L"] for i in nd["rf_idx"]]
    root = cert["root"]
    root["rfZ"] = [nodes[i]["Z"] for i in root["rf_idx"]]
    root["rfL"] = [nodes[i]["L"] for i in root["rf_idx"]]

    lines = [engine.rstrip(), f"def witG : List (Nat × Nat × Nat) := [{wit_pairs}]"]
    for i, nd in enumerate(nodes):
        lines.extend(fmt_node(f"rf_f_{i}", nd))
    lines.extend(fmt_node("root_f", root))

    lines.append("set_option maxHeartbeats 0 in")
    lines.append(f"theorem main_thm : HasCircuitSize 6 (fOf tabT) {V} ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → {V} ≤ t :=")
    if nlb == 2:
        p0, p1, p2, p3 = ch
        lines.append(
            f"  thm_nm2 (p0 := {p0}) (p1 := {p1}) (p2 := {p2}) (p3 := {p3}) witG {out_wire} (by decide +kernel) (by decide)"
        )
        lines.append("    (by decide) (by decide) (by decide) (by decide)")
        lines.append("    (by decide) (by decide) (by decide)")
        lines.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        lines.append("    (by decide +kernel) root_f")
    else:
        p0, p1 = ch
        lines.append(
            f"  thm_nm1 (p0 := {p0}) (p1 := {p1}) witG {out_wire} (by decide +kernel) (by decide)"
        )
        lines.append("    (by decide) (by decide) (by decide)")
        lines.append("    (by decide +kernel) (by decide +kernel)")
        lines.append("    (by decide +kernel) root_f")

    lines.append("")
    lines.append(f"end PEqualNP.Outside.{mod}")
    lines.append("")
    lines.append(
        f"theorem PEqualNP.Outside.{mod} : "
        f"PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) {V} ∧ "
        f"∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → {V} ≤ t :="
    )
    lines.append(f"  PEqualNP.Outside.{mod}.main_thm")
    return "\n".join(lines) + "\n"


def run_cgp_fast(T: int, k: int, secs: float, threads: int) -> list[list[int]] | None:
    if ensure_cgp_fast() is None:
        return None
    try:
        p = subprocess.run(
            [str(CGPF_BIN), str(T), str(k), f"{secs:.2f}", str(threads), str(1 + (T & 0xFFFF))],
            capture_output=True,
            text=True,
            timeout=secs + 4.0,
        )
    except subprocess.TimeoutExpired:
        return None
    if p.returncode != 0 or not p.stdout.strip():
        return None
    raw = p.stdout.strip().split()
    rk = int(raw[0])
    gates = [[int(raw[1 + 3 * j]), int(raw[2 + 3 * j]), max(0, int(raw[3 + 3 * j]))] for j in range(rk)]
    if eval6(gates) != T:
        return None
    return gates


def solve_lb_first(num: str, T: int, vmax: int, out_dir: Path) -> tuple[bool, Path | None, int, set[int]]:
    tried_k: set[int] = set()
    if ensure_lowu() is None or ensure_cgp_fast() is None or not ENGINE.is_file():
        return False, None, 0, tried_k
    nlb, ch = find_markov(T)
    if nlb == 0:
        return False, None, 0, tried_k

    lowu_ms = int(os.environ.get("V6_LOWU_MS", "2500"))
    cgp_t = float(os.environ.get("V6_CGP_T", "6.0"))
    cgp_thr = int(os.environ.get("V6_CGP_THREADS", "4"))

    max_L = min(vmax - nlb, 12)
    min_L = max(1, max_L - 4)
    best_cert = None
    best_L = 0
    for L in range(max_L, min_L - 1, -1):
        try:
            p = subprocess.run(
                [str(LOWU_BIN), str(T), str(L), str(lowu_ms)],
                capture_output=True,
                text=True,
                timeout=lowu_ms / 1000.0 + 3.0,
            )
        except subprocess.TimeoutExpired:
            continue
        if p.returncode == 0 and p.stdout.strip():
            cert = json.loads(p.stdout)
            if cert.get("ok"):
                best_cert = cert
                best_L = L
                break

    if best_cert is None:
        log(f"lowu_gen failed for L={min_L}..{max_L}")
        return False, None, 0, tried_k

    k_lb = best_L + nlb
    tried_k.add(k_lb)
    log(f"L-meta-{num} vmax={vmax} markov={nlb} LB k>={k_lb} (L={best_L})")
    gates = run_cgp_fast(T, k_lb, cgp_t, cgp_thr)
    if gates is None or len(gates) != k_lb:
        log(f"cgp6_fast miss at k={k_lb} in {cgp_t:.1f}s")
        return False, None, 0, tried_k

    lean_text = emit_lowu_lean(num, T, k_lb, gates, nlb, ch, best_cert)
    nb = len(lean_text.encode("utf-8"))
    if nb >= 524288:
        log(f"lowu lean file {nb} bytes >= 524288")
        return False, None, 0, tried_k

    out_path = out_dir / f"V_meta_{num}__k{k_lb}.lean"
    out_path.write_text(lean_text, encoding="utf-8")
    log(f"OK lowu k={k_lb} bytes={nb}")
    return True, out_path, k_lb, tried_k


def gates_to_circuit_lean(gates: list[list[int]]) -> str:
    op_name = {0: "and", 1: "or", 2: "not"}
    parts = []
    for o, a, b in gates:
        if o == 2:
            parts.append(f"⟨.not, [{a}]⟩")
        else:
            parts.append(f"⟨.{op_name[o]}, [{a}, {b}]⟩")
    return f"⟨[{', '.join(parts)}], {6 + len(gates) - 1}⟩"


def solve_v6front(
    num: str,
    T: int,
    vmax: int,
    out_dir: Path,
    *,
    skip_k: set[int] | None = None,
    min_k: int = 12,
) -> tuple[bool, Path | None, int]:
    if ensure_v6front() is None or not V6F_TMPL.is_file() or ensure_cgp_fast() is None:
        return False, None, 0
    max_lay = int(os.environ.get("V6_FRONT_MAX_LAYER", "512"))
    max_tot = int(os.environ.get("V6_FRONT_MAX_STATES", "600"))
    cgp_t = float(os.environ.get("V6_CGP_T", "8.0"))
    cgp_thr = int(os.environ.get("V6_CGP_THREADS", "2"))

    hi = min(vmax, 14)
    skipped = skip_k or set()
    for k_cand in range(hi, max(12, min_k) - 1, -1):
        if k_cand in skipped:
            continue
        try:
            pr = subprocess.run(
                [str(V6F_BIN), "--probe", str(T), str(k_cand), str(max_lay), str(max_tot)],
                capture_output=True,
                text=True,
                timeout=12.0,
            )
        except subprocess.TimeoutExpired:
            continue
        if pr.returncode != 0:
            continue
        st_line = pr.stdout.strip().splitlines()[-1] if pr.stdout.strip() else ""
        log(f"L-meta-{num} v6front LB k>={k_cand} ({st_line})")
        gates = run_cgp_fast(T, k_cand, cgp_t, cgp_thr)
        if gates is None or len(gates) != k_cand:
            log(f"L-meta-{num} cgp6_fast miss at k={k_cand} in {cgp_t:.1f}s")
            continue
        ns = f"PEqualNP.Outside.V_meta_{num}__k{k_cand}"
        out_path = out_dir / f"V_meta_{num}__k{k_cand}.lean"
        wit = gates_to_circuit_lean(gates)
        try:
            em = subprocess.run(
                [
                    str(V6F_BIN),
                    "--emit",
                    str(T),
                    str(k_cand),
                    ns,
                    ns,
                    wit,
                    str(V6F_TMPL),
                    str(out_path),
                    str(max_lay),
                    str(max_tot),
                ],
                capture_output=True,
                text=True,
                timeout=15.0,
            )
        except subprocess.TimeoutExpired:
            continue
        if em.returncode != 0 or not out_path.is_file():
            log(f"L-meta-{num} v6front emit failed: {em.stderr.strip()}")
            continue
        nb = out_path.stat().st_size
        if nb >= 524288:
            log(f"L-meta-{num} v6front too large: {nb} bytes")
            out_path.unlink(missing_ok=True)
            continue
        log(f"OK v6front k={k_cand} bytes={nb} ({em.stdout.strip()})")
        return True, out_path, k_cand
    return False, None, 0


def cgp_find_k(table: int, k: int, secs: float, workers: int = 4) -> tuple[int, list[list[int]]] | None:
    if ensure_cgp() is None:
        return None
    procs = [
        subprocess.Popen(
            [str(CGP_BIN), str(table), str(k), f"{secs:.2f}", str(1 + i * 97 + k * 13)],
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
        )
        for i in range(workers)
    ]
    winner = None
    try:
        while procs:
            for p in list(procs):
                rc = p.poll()
                if rc is None:
                    continue
                procs.remove(p)
                out = (p.stdout.read() if p.stdout else "").strip()
                if rc == 0 and out:
                    raw = out.split()
                    rk = int(raw[0])
                    gates = [[int(raw[1 + 3 * j]), int(raw[2 + 3 * j]), max(0, int(raw[3 + 3 * j]))] for j in range(rk)]
                    if eval6(gates) == table:
                        winner = (rk, gates)
                        break
            if winner is not None:
                break
            time.sleep(0.02)
    finally:
        for p in procs:
            try:
                p.kill()
            except OSError:
                pass
            try:
                p.wait(timeout=1)
            except Exception:
                pass
    return winner


def find_min_circuit(table: int, vmax: int, workers: int) -> tuple[int, list[list[int]]] | None:
    init_t = float(os.environ.get("V6_CGP_INIT", "3.0"))
    step_t = float(os.environ.get("V6_CGP_STEP", "1.0"))
    res = cgp_find_k(table, vmax, init_t, workers=workers)
    if res is None:
        return None
    best_k, best_gates = res
    while best_k > 1:
        nxt = cgp_find_k(table, best_k - 1, step_t, workers=workers)
        if nxt is None:
            break
        best_k, best_gates = nxt
    return best_k, best_gates


def run_gen10(num: str, table: int, k: int, gates: list[list[int]], out_dir: Path, tl: int) -> tuple[bool, Path | None, str]:
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump({"circuit": gates}, tf)
        gpath = tf.name
    env = os.environ.copy()
    env.setdefault("GEN_POOL_ROUNDS", "0")
    env["GEN_CHUNK"] = "32" if k <= 10 else "8"
    try:
        proc = subprocess.run(
            [sys.executable, str(GEN10), num, str(table), str(k), "--gates", gpath, "--out", str(out_dir), "--tl", str(tl)],
            capture_output=True,
            text=True,
            env=env,
        )
        out_lean = out_dir / f"V_meta_{num}__k{k}.lean"
        if proc.returncode == 0 and out_lean.is_file():
            return True, out_lean, proc.stderr
        return False, None, (proc.stderr or proc.stdout).strip()
    finally:
        try:
            os.remove(gpath)
        except OSError:
            pass


def main() -> int:
    if len(sys.argv) < 3:
        print("usage: solve.py <row.json> <out_dir>", file=sys.stderr)
        return 2
    row_path, out_dir = sys.argv[1], Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)

    row = json.loads(Path(row_path).read_text(encoding="utf-8"))
    num, table, vmax = extract_unit_and_table(row, row_path)
    log(f"L-meta-{num} T={table} vmax={vmax}")

    # Stage 1: LB-first LowU + Markov-1/2 + cgp6_fast (0.1-2s for k<=14)
    ok, lean_path, k, tried_k = solve_lb_first(num, table, vmax, out_dir)
    if ok and lean_path is not None:
        print(f"OK {lean_path.resolve()} k={k}")
        return 0

    # Stage 2: ExactFront chunked-BFS certifier (k=12..14, capped at 600 states)
    if vmax >= 12:
        ok, lean_path, k = solve_v6front(num, table, vmax, out_dir, skip_k=tried_k)
        if ok and lean_path is not None:
            print(f"OK {lean_path.resolve()} k={k}")
            return 0

    # Stage 3: Fallback cgp6 UB descent + gen10_dev (monotone markov=0 or k<=10 edge cases)
    workers = int(os.environ.get("V6_CGP_WORKERS", "4"))
    tl = int(os.environ.get("V6_LB_TL", "45"))
    found = find_min_circuit(table, vmax, workers=workers)
    if found is None:
        log(f"cgp6 failed to find <= {vmax}-gate circuit")
        return 3

    k, gates = found
    log(f"cgp6 fallback UB k={k}")
    ok, lean_path, err = run_gen10(num, table, k, gates, out_dir, tl=tl)
    if not ok and "524288" in err:
        log(f"k={k} exceeded 512KB limit; retrying gen10 with GEN_POOL_ROUNDS=2")
        os.environ["GEN_POOL_ROUNDS"] = "2"
        ok, lean_path, err = run_gen10(num, table, k, gates, out_dir, tl=tl)
    if not ok and k > 1 and ("not minimal" in err.lower() or "counterexample" in err.lower() or "circuit exists" in err.lower()):
        log(f"k={k} not minimal; retrying cgp6 at k={k-1}")
        retry = cgp_find_k(table, k - 1, float(os.environ.get("V6_CGP_RETRY", "4.0")), workers=workers)
        if retry is not None:
            k, gates = retry
            ok, lean_path, err = run_gen10(num, table, k, gates, out_dir, tl=tl)

    if ok and lean_path is not None:
        log(f"OK gen10 k={k} bytes={lean_path.stat().st_size}")
        print(f"OK {lean_path.resolve()} k={k}")
        return 0

    log(f"FAIL L-meta-{num} k={k}: {err[-240:]}")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
