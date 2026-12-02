#!/usr/bin/env python3
"""Self-contained value6 solver: 6-input exact AND/OR/NOT fan-in-2 circuit size (HasCircuitSize 6).

Two-stage deterministic pipeline (zero external SAT/repo dependencies):
  1. Upper bound: native 64-bit CGP (`cgp6.c`, ~60M evals/s) with parallel multi-seed descent from vmax.
  2. Lower bound + Lean 4 proof: `gen10_dev.py` slice-cut kernel-checked certificate (handles k=1..12).
Prints `OK <path> k=<k>` per both Zama SolverRegistry and pequalnp-auto families.py contracts.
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
GEN10 = HERE / "gen10_dev.py"

T0 = time.monotonic()


def log(msg: str) -> None:
    print(f"[value6 {time.monotonic() - T0:5.1f}s] {msg}", file=sys.stderr, flush=True)


def ensure_cgp() -> Path:
    if not CGP_BIN.is_file() or CGP_BIN.stat().st_mtime < CGP_SRC.stat().st_mtime:
        subprocess.check_call(["cc", "-O3", str(CGP_SRC), "-o", str(CGP_BIN)])
    return CGP_BIN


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
    vmax = int(inner.get("value_max") or 10)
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


def cgp_find_k(table: int, k: int, secs: float, workers: int = 4) -> tuple[int, list[list[int]]] | None:
    """Run `workers` parallel cgp6 seeds for at most `secs` seconds; return first valid circuit."""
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
    """Find smallest circuit by descending cgp6 from vmax."""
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
    ensure_cgp()

    row = json.loads(Path(row_path).read_text(encoding="utf-8"))
    num, table, vmax = extract_unit_and_table(row, row_path)
    workers = int(os.environ.get("V6_CGP_WORKERS", "4"))
    tl = int(os.environ.get("V6_LB_TL", "45"))

    log(f"L-meta-{num} T={table} vmax={vmax}")
    found = find_min_circuit(table, vmax, workers=workers)
    if found is None:
        log(f"cgp6 failed to find <= {vmax}-gate circuit")
        return 3

    k, gates = found
    log(f"cgp6 UB k={k}")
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
            log(f"cgp6 retry UB k={k}")
            ok, lean_path, err = run_gen10(num, table, k, gates, out_dir, tl=tl)

    if ok and lean_path is not None:
        log(f"OK k={k} bytes={lean_path.stat().st_size}")
        print(f"OK {lean_path.resolve()} k={k}")
        return 0

    log(f"FAIL L-meta-{num} k={k}: {err[-240:]}")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
