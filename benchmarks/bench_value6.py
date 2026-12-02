#!/usr/bin/env python3
"""Reproducible benchmark for Zama's self-contained value6 solver (HasCircuitSize 6).

Compares the native u64 CGP + XOR-fixed slice-cut certificate solver against the
recorded pre-refactor kissat/gen_value baseline on 10 real units from wave e2c6b99338.

Usage:
  python3 benchmarks/bench_value6.py [--limit N] [--lean <pequalnp-proofs/lean>] [--json out.json]
"""
from __future__ import annotations

import argparse
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from zama_core.registry import SolverRegistry
from zama_core.upstream import prelint_lean


def main() -> int:
    ap = argparse.ArgumentParser(description="Benchmark Zama value6 solver on real HasCircuitSize 6 corpus")
    ap.add_argument("--corpus", default=str(ROOT / "benchmarks" / "corpus_value6.json"))
    ap.add_argument("--limit", type=int, default=0, help="Run only first N units (0 = all)")
    ap.add_argument("--lean", default="", help="Optional path to pequalnp-proofs/lean for kernel verification")
    ap.add_argument("--json", dest="json_out", default="", help="Optional path to write JSON report")
    args = ap.parse_args()

    corpus = json.loads(Path(args.corpus).read_text(encoding="utf-8"))
    if args.limit > 0:
        corpus = corpus[: args.limit]

    reg = SolverRegistry(ROOT / "solvers")
    spec = next((s for s in reg.solvers if s.name == "value6"), None)
    if spec is None:
        print("value6 solver not found in registry", file=sys.stderr)
        return 1

    # Ensure native binary is built
    for name, ok, msg in reg.build_all():
        if name == "value6" and not ok:
            print(f"build failed: {msg}", file=sys.stderr)
            return 1

    results = []
    out_root = Path(tempfile.mkdtemp(prefix="zama_bench_v6_"))
    try:
        print(f"| Unit | vmax | Baseline (old) | Zama v1.2 | Proof size | Pre-lint | Lean 4 |")
        print(f"|---|---:|---|---:|---:|---|---|")
        for row in corpus:
            uid = row["id"]
            rp = out_root / f"{uid}.row.json"
            rp.write_text(json.dumps(row), encoding="utf-8")
            u_out = out_root / uid
            res = reg.run(spec, rp, u_out)
            size_b = res.lean_path.stat().st_size if (res.ok and res.lean_path) else 0
            lint_ok = prelint_lean(res.lean_path).ok if (res.ok and res.lean_path) else False
            lean_str = "-"
            lean_ok = None
            lean_s = None
            if args.lean and res.ok and res.lean_path:
                t0 = time.monotonic()
                lp = subprocess.run(
                    ["lake", "env", "lean", str(res.lean_path)],
                    cwd=args.lean,
                    capture_output=True,
                    text=True,
                    timeout=180,
                )
                lean_s = round(time.monotonic() - t0, 1)
                lean_ok = lp.returncode == 0
                lean_str = f"OK ({lean_s}s)" if lean_ok else f"FAIL ({lean_s}s)"
            k_val = None
            if res.ok and res.lean_path:
                import re
                mk = re.search(r"__k(\d+)\.lean$", res.lean_path.name)
                if mk:
                    k_val = int(mk.group(1))
            rec = {
                "id": uid,
                "vmax": row["value_max"],
                "k": k_val,
                "baseline_s": row["baseline_s"],
                "baseline_status": row["baseline_status"],
                "ok": res.ok,
                "elapsed_s": round(res.elapsed_s, 2),
                "size_bytes": size_b,
                "prelint_ok": lint_ok,
                "lean_ok": lean_ok,
                "lean_s": lean_s,
                "reason": res.reason,
            }
            results.append(rec)
            z_str = f"k={k_val} ({rec['elapsed_s']:.2f}s)" if res.ok else f"FAIL ({rec['elapsed_s']:.2f}s)"
            sz_str = f"{size_b // 1024} KB" if size_b else "-"
            print(f"| {uid} | {row['value_max']} | {row['baseline_status']} | {z_str} | {sz_str} | {'OK' if lint_ok else 'FAIL'} | {lean_str} |")

        solved = sum(1 for r in results if r["ok"] and r["prelint_ok"])
        total = len(results)
        base_total_s = sum(r["baseline_s"] for r in results)
        new_total_s = sum(r["elapsed_s"] for r in results)
        speedup = base_total_s / new_total_s if new_total_s > 0 else 0.0
        summary = {
            "total": total,
            "baseline_solved": 0,
            "zama_solved": solved,
            "baseline_total_s": round(base_total_s, 1),
            "zama_total_s": round(new_total_s, 2),
            "wall_speedup_x": round(speedup, 1),
            "results": results,
        }
        print(
            f"\nSummary: {solved}/{total} solved + pre-linted (baseline: 0/{total}) | "
            f"Total time: {new_total_s:.1f}s vs {base_total_s:.1f}s ({speedup:.1f}x faster)"
        )
        if args.json_out:
            Path(args.json_out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        return 0 if solved == total else 1
    finally:
        shutil.rmtree(out_root, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
