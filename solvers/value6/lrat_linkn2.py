#!/usr/bin/env python3
"""lrat_linkn2.py — LRAT-backed value6 solver using PEqualNP.Library.LRAT.LinkN2.

Generates the exact DIMACS CNF matching `PEqualNP.Library.LRAT.LinkN.enc2 6 s (rowFun 6 f) rows`,
solves it with CaDiCaL (`--lrat --no-binary`), trims & packs the RUP LRAT certificate, and emits a
<524288-byte Lean 4 proof file using `PEqualNP.Library.LRAT.LinkN.size_of_unsat2`.

Usage:
  lrat_linkn2.py <N> <T_u64> <k> [--gates <json_or_path>] --out <outdir>
                 [--tl <sec>] [--rows <csv>] [--seg <hints>] [--seed <int>]
                 [--cadical <path>] [--sat-only]

Here <k> is the target circuit size (so UNSAT is proved for s = k - 1 gates).
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

MAX_BYTES = 524288


def build_enc2_cnf(n: int, s: int, table: int, rows: list[int]) -> tuple[int, list[list[int]]]:
    """Build DIMACS clauses matching `PEqualNP.Library.LRAT.LinkN.enc2 n s (rowFun n f) rows`
    clause-for-clause in exact order.

    Variable numbering:
      wd = 2^n + n + s + 2
      ix(kd, j, a) = (kd * (s + 1) + j) * wd + a
      P(v) = +(v + 1), Q(v) = -(v + 1)
    """
    R = 1 << n
    wd = R + n + s + 2

    def ix(kd: int, j: int, a: int) -> int:
        return (kd * (s + 1) + j) * wd + a

    def P(v: int) -> int:
        return v + 1

    def Q(v: int) -> int:
        return -(v + 1)

    def L(v: int, b: bool) -> int:
        return P(v) if b else Q(v)

    def bit(r: int, k: int) -> bool:
        return ((r >> k) & 1) == 1

    def g(r: int) -> bool:
        return ((table >> r) & 1) == 1

    F: list[list[int]] = []

    # 1. fOp
    for j in range(s):
        F.append([P(ix(0, j, 0)), P(ix(0, j, 1)), P(ix(0, j, 2)), P(ix(0, j, 3))])

    # 2. fSrcAlo
    for e in (1, 2):
        for j in range(s):
            F.append([P(ix(e, j, k)) for k in range(n + j + 1)])

    # 3. fSrcEq
    for e in (1, 2):
        for j in range(s):
            for r in rows:
                for k in range(n + j + 1):
                    if k < n:
                        F.append([Q(ix(e, j, k)), L(ix(e + 3, j, r), bit(r, k))])
                    elif k < n + j:
                        F.append([Q(ix(e, j, k)), Q(ix(e + 3, j, r)), P(ix(3, k - n, r))])
                        F.append([Q(ix(e, j, k)), P(ix(e + 3, j, r)), Q(ix(3, k - n, r))])
                    else:
                        F.append([Q(ix(e, j, k)), Q(ix(e + 3, j, r))])

    # 4. fGate
    for j in range(s):
        o0, o1, o2, o3 = ix(0, j, 0), ix(0, j, 1), ix(0, j, 2), ix(0, j, 3)
        for r in rows:
            w, u1, u2 = ix(3, j, r), ix(4, j, r), ix(5, j, r)
            F.append([Q(o0), Q(w), P(u1)])
            F.append([Q(o0), Q(w), P(u2)])
            F.append([Q(o0), P(w), Q(u1), Q(u2)])
            F.append([Q(o1), P(w), Q(u1)])
            F.append([Q(o1), P(w), Q(u2)])
            F.append([Q(o1), Q(w), P(u1), P(u2)])
            F.append([Q(o2), P(w)])
            F.append([Q(o3), P(w), P(u1)])
            F.append([Q(o3), Q(w), Q(u1)])

    # 5. fOutAlo
    F.append([P(ix(6, 0, k)) for k in range(n + s + 1)])

    # 6. fOutEq
    for r in rows:
        gr = g(r)
        for k in range(n + s + 1):
            if k < n:
                if bit(r, k) != gr:
                    F.append([Q(ix(6, 0, k))])
            elif k < n + s:
                F.append([Q(ix(6, 0, k)), L(ix(3, k - n, r), gr)])
            elif gr:
                F.append([Q(ix(6, 0, k))])

    # 7. fOut
    if s > 0:
        F.append([P(ix(6, 0, n + s - 1)), P(ix(7, s - 1, 0))])

    # 8. fPad
    for j in range(s):
        pj = ix(7, j, 0)
        F.append([Q(pj), P(ix(0, j, 2))])
        F.append([Q(pj), P(ix(1, j, n + j))])
        F.append([Q(pj), P(ix(2, j, n + j))])
        F.append([P(pj), Q(ix(0, j, 2))])
        F.append([P(pj), Q(ix(1, j, n + j))])
        F.append([P(pj), Q(ix(2, j, n + j))])

    # 9. fPre
    for j in range(s - 1):
        F.append([Q(ix(7, j + 1, 0)), P(ix(7, j, 0))])

    # 10. fPadRd
    for j in range(s):
        for i in range(j):
            F.append([Q(ix(7, i, 0)), Q(ix(1, j, n + i))])
            F.append([Q(ix(7, i, 0)), Q(ix(2, j, n + i))])

    # 11. fOrd
    for j in range(s):
        pj = ix(7, j, 0)
        o3 = ix(0, j, 3)
        for k in range(n + j + 1):
            for l in range(k + 1):
                cl = [Q(ix(1, j, k)), Q(ix(2, j, l)), P(pj)]
                if l == k:
                    cl.append(P(o3))
                F.append(cl)

    # 12. fUsed
    for j in range(s - 1):
        F.append(
            [P(ix(1, j + 1 + t, n + j)) for t in range(s - 1 - j)]
            + [P(ix(2, j + 1 + t, n + j)) for t in range(s - 1 - j)]
            + [P(ix(7, j, 0))]
        )

    # 13. fNot
    for j in range(s):
        o3 = ix(0, j, 3)
        for k in range(n + j + 1):
            F.append([Q(o3), Q(ix(1, j, k)), P(ix(2, j, k))])

    # 14. fNotNot
    for j in range(s):
        o3j = ix(0, j, 3)
        for i in range(j):
            F.append([Q(o3j), Q(ix(0, i, 3)), Q(ix(1, j, n + i))])

    # 15. fLex (LinkN2)
    for j in range(s - 1):
        base = [P(ix(7, j, 0)), P(ix(1, j + 1, n + j)), P(ix(2, j + 1, n + j))]
        for a in range(n + j + 1):
            for b in range(a):
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, b))] + base)
            for c in range(n + j + 1):
                for d in range(c):
                    F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, d))] + base)
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, c)), Q(ix(0, j, 1))] + base)
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, c)), Q(ix(0, j + 1, 0))] + base)

    nvars = 8 * (s + 1) * wd
    return nvars, F


def write_dimacs(path: Path, nvars: int, clauses: list[list[int]]) -> None:
    with path.open("w", encoding="utf-8") as fh:
        fh.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            fh.write(" ".join(map(str, c)) + " 0\n")


def find_cadical(explicit: str | None = None) -> str:
    if explicit:
        return explicit
    for cand in ("cadical", "/opt/homebrew/bin/cadical", "/usr/local/bin/cadical"):
        p = shutil.which(cand)
        if p:
            return p
    raise FileNotFoundError("cadical not found in PATH")


def run_cadical_lrat(
    cnf_path: Path,
    lrat_path: Path,
    *,
    cadical_bin: str | None = None,
    timeout: float | None = None,
    seed: int = 2,
    rup_only: bool = True,
) -> tuple[int, float, str]:
    """Run CaDiCaL with ASCII LRAT output.
    Returns (returncode, elapsed_sec, stderr_or_stdout).
    Exit codes: 20 = UNSAT, 10 = SAT, -1 = timeout.
    """
    exe = find_cadical(cadical_bin)
    cmd = [
        exe,
        "-q",
        "--unsat",
        f"--seed={seed}",
        "--lrat",
        "--no-binary",
    ]
    if rup_only:
        # Disable RAT-producing inprocessing so all LRAT steps are pure RUP (positive hints only),
        # as required by PEqualNP.Library.LRAT.Checker.
        cmd.extend([
            "--elim=false",
            "--factor=false",
            "--congruence=false",
            "--block=false",
            "--cover=false",
            "--condition=false",
            "--decompose=false",
        ])
    cmd.extend([str(cnf_path), str(lrat_path)])
    t0 = time.monotonic()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        return proc.returncode, time.monotonic() - t0, (proc.stderr or proc.stdout).strip()
    except subprocess.TimeoutExpired:
        return -1, time.monotonic() - t0, "timeout"


def _dimacs_to_checker_lit(x: int) -> int:
    return 2 * x if x > 0 else 2 * (-x) + 1


def trim_and_pack_lrat(
    dimacs_clauses: list[list[int]],
    lrat_path: Path,
    *,
    seg_hints: int = 60000,
    rank_keys: bool = False,
) -> dict:
    """Parse, trim, annotate unit literals, assign trie keys, segment, and pack an ASCII LRAT file."""
    clauses = [[_dimacs_to_checker_lit(x) for x in c] for c in dimacs_clauses]
    m = len(clauses)

    steps: list[tuple[int, list[int], list[int]]] = []
    with lrat_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            t = line.split()
            if not t or t[1] == "d":
                continue
            cid = int(t[0])
            z = t.index("0", 1)
            hints = [int(h) for h in t[z + 1 : -1]]
            if any(h <= 0 for h in hints):
                raise ValueError(f"RAT hint in clause {cid}: Checker.lean supports RUP hints only")
            lits = [_dimacs_to_checker_lit(int(x)) for x in t[1:z]]
            steps.append((cid, lits, hints))
            if z == 1:
                break

    if not steps or steps[-1][1]:
        raise ValueError("LRAT proof does not derive empty clause")

    # Backward trim from empty clause
    adds = {st[0]: st for st in steps}
    need = {steps[-1][0]}
    stack = [steps[-1][0]]
    while stack:
        cur = stack.pop()
        for h in adds[cur][2]:
            if h > m and h not in need:
                need.add(h)
                stack.append(h)
    steps = [st for st in steps if st[0] in need]

    # Annotate unit literals after each hint; stop at first conflict
    cl: dict[int, list[int]] = {i + 1: c for i, c in enumerate(clauses)}
    annotated: list[tuple[int, list[int], list[int]]] = []
    for cid, lits, hints in steps:
        Fset = set(lits)
        hout: list[int] = []
        ok = False
        for h in hints:
            U = set(cl[h]) - Fset
            if not U:
                hout.append(h)
                ok = True
                break
            if len(U) != 1:
                raise ValueError(f"hint {h} of step {cid} leaves {len(U)} literals")
            u = next(iter(U))
            hout.append(h)
            hout.append(u)
            Fset.add(u ^ 1)
        if not ok:
            raise ValueError(f"step {cid}: no conflict")
        cl[cid] = lits
        annotated.append((cid, lits, hout))
    steps = annotated

    # Assign trie keys
    uses = Counter(h for _, _, hs in steps for h in hs[0::2])
    key: dict[int, int] = {}
    if rank_keys:
        for r, (h, _) in enumerate(uses.most_common()):
            key[h] = r
    else:
        for h in sorted(h for h in uses if h <= m):
            key[h] = len(key)
        for cid, _, _ in steps:
            key[cid] = len(key)
    nxt = len(key)
    for cid, _, _ in steps:
        if cid not in key:
            key[cid] = nxt
            nxt += 1

    fk = [key[i + 1] + 1 if (i + 1) in key else 0 for i in range(m)]

    def steptoks(st: tuple[int, list[int], list[int]]) -> list[int]:
        cid, lits, hs = st
        return [key[cid]] + lits + [0] + [key[x] if j % 2 == 0 else x for j, x in enumerate(hs)]

    # Segment by hint count
    segs: list[list[tuple[int, list[int], list[int]]]] = [[]]
    cnt = 0
    for st in steps:
        segs[-1].append(st)
        cnt += (len(st[2]) + 1) // 2
        if seg_hints and cnt >= seg_hints:
            segs.append([])
            cnt = 0
    if not segs[-1]:
        segs.pop()

    last_use: dict[int, int] = {}
    for j, st in enumerate(steps):
        for h in st[2][0::2]:
            last_use[h] = j
    created = {st[0]: j for j, st in enumerate(steps)}

    bounds: list[list[int]] = []
    j0 = 0
    for sg in segs[:-1]:
        j0 += len(sg)
        live = [h for h, lj in last_use.items() if lj >= j0 and (h <= m or created[h] < j0)]
        bounds.append(sorted(live, key=lambda h: key[h]))

    alltoks = [t for st in steps for t in steptoks(st)]
    btoks = [[x for h in b for x in [key[h] + 1] + cl[h] + [0]] for b in bounds]
    max_tok = max([max(alltoks), max(fk)] + [max(b) for b in btoks if b])
    W = max(1, max_tok.bit_length())
    K = 1024 // W

    def pack(ts: list[int]) -> list[int]:
        words: list[int] = []
        for idx in range(0, len(ts), K):
            w = 1
            for t in reversed(ts[idx : idx + K]):
                w = (w << W) | t
            words.append(w)
        return words

    seg_words = [pack([t for st in sg for t in steptoks(st)]) for sg in segs]
    bound_words = [pack(bt) for bt in btoks]
    total_hints = sum((len(st[2]) + 1) // 2 for st in steps)

    return {
        "clauses": m,
        "steps": len(steps),
        "hints": total_hints,
        "W": W,
        "fk_words": pack(fk),
        "seg_words": seg_words,
        "bound_words": bound_words,
        "live_at_cuts": [len(b) for b in bounds],
    }


def _fmt_words_def(name: str, ws: list[int], chunk: int = 2000) -> str:
    parts: list[str] = []
    out: list[str] = []
    for k in range(0, len(ws), chunk):
        pname = f"{name}_{k // chunk}"
        out.append(f"def {pname} : List Nat := [\n" + ",\n".join(map(str, ws[k : k + chunk])) + "]\n")
        parts.append(pname)
    out.append(f"def {name} : List Nat := " + (" ++ ".join(parts) if parts else "[]") + "\n")
    return "\n".join(out)


def _fmt_gate(g: list[int]) -> str:
    op, a, b = g[0], g[1], g[2]
    if op == 0:
        return f"⟨.and, [{a}, {b}]⟩"
    if op == 1:
        return f"⟨.or, [{a}, {b}]⟩"
    return f"⟨.not, [{a}]⟩"


def emit_lean(
    num: str,
    table: int,
    k: int,
    rows: list[int],
    packed: dict,
    gates: list[list[int]] | None = None,
    chunk: int = 2000,
) -> str:
    """Emit a self-contained Lean 4 file using `PEqualNP.Library.LRAT.LinkN2`."""
    s = k - 1
    mod = f"V_meta_{num}__k{k}"
    ns = f"PEqualNP.Outside.{mod}"
    W = packed["W"]
    seg_words = packed["seg_words"]
    bound_words = packed["bound_words"]
    rows_str = "[" + ", ".join(map(str, rows)) + "]"

    lines: list[str] = [
        "import PEqualNP.Defs",
        "import PEqualNP.Library.LRAT.LinkN2",
        "",
        f"/-! LRAT LinkN2 proof for L-meta-{num} (T={table}, k={k}, s={s}).",
        f"    clauses={packed['clauses']}, steps={packed['steps']}, hints={packed['hints']}, W={W}, segs={len(seg_words)} -/",
        "",
        "set_option linter.style.nameCheck false",
        "",
        f"namespace {ns}",
        "open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN",
        "open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity",
        "",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "",
        f"def fn (x : Fin 6 → Bool) : Bool := ({table} : ℕ).testBit (tableIndex x)",
        f"def rows : List ℕ := {rows_str}",
        f"def gFast (r : ℕ) : Bool := ({table} : ℕ).testBit r",
        f"def F : List (List ℕ) := enc2 6 {s} gFast rows",
        "",
        f"theorem F_eq : enc2 6 {s} (rowFun 6 fn) rows = F := by",
        "  have hrow : ∀ r ∈ rows, rowFun 6 fn r = gFast r := by decide +kernel",
        f"  have hout : fOutEq 6 {s} (rowFun 6 fn) rows = fOutEq 6 {s} gFast rows := by",
        "    unfold fOutEq",
        "    refine List.flatMap_congr fun r hr => List.flatMap_congr fun k _ => ?_",
        "    simp only [outEq, hrow r hr]",
        "  unfold F enc2 enc",
        "  rw [hout]",
        "",
        _fmt_words_def("c_Kw", packed["fk_words"], chunk),
        f"noncomputable def c_K : List Nat := unpack {W} c_Kw",
        "",
    ]

    if len(seg_words) == 1:
        lines.append(_fmt_words_def("c_P", seg_words[0], chunk))
        lines.append("theorem unsat_fast : ¬ FormulaSat F :=")
        lines.append(f"  checkW_sound F c_K {W} c_P (by decide +kernel)")
        lines.append("")
    else:
        for b, bw in enumerate(bound_words):
            lines.append(_fmt_words_def(f"c_B{b + 1}w", bw, chunk))
            lines.append(f"noncomputable def c_B{b + 1} : List (List Nat) := decodeF (unpack {W} c_B{b + 1}w)")
            lines.append("")
        nseg = len(seg_words)
        for idx, sw in enumerate(seg_words):
            lines.append(_fmt_words_def(f"c_S{idx}", sw, chunk))
            if idx == 0:
                lines.append(f"theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=")
                lines.append(f"  checkFirst_sound F c_K {W} c_S0 c_B1 (by decide +kernel)")
            elif idx < nseg - 1:
                lines.append(f"theorem seg{idx} : ∀ a, EntriesSat a c_B{idx} → EntriesSat a c_B{idx + 1} :=")
                lines.append(f"  checkSeg_sound c_B{idx} {W} c_S{idx} c_B{idx + 1} (by decide +kernel)")
            else:
                lines.append(f"theorem seg{idx} : ∀ a, EntriesSat a c_B{idx} → False :=")
                lines.append(f"  checkLast_sound c_B{idx} {W} c_S{idx} (by decide +kernel)")
            lines.append("")
        expr = "seg0 a ha"
        for idx in range(1, nseg):
            expr = f"seg{idx} a ({expr})"
        lines.append(f"theorem unsat_fast : ¬ FormulaSat F := fun ⟨a, ha⟩ =>")
        lines.append(f"  {expr}")
        lines.append("")

    lines.extend([
        f"theorem unsat : ¬ FormulaSat (enc2 6 {s} (rowFun 6 fn) rows) := by",
        "  rw [F_eq]; exact unsat_fast",
        "",
        f"theorem lower : ∀ t : ℕ, HasCircuitSize 6 fn t → {k} ≤ t :=",
        f"  size_of_unsat2 6 {s} fn rows (by decide) unsat",
        "",
    ])

    if gates is not None:
        gate_list = ",\n    ".join(_fmt_gate(g) for g in gates)
        out_wire = 6 + len(gates) - 1
        rcases_pat = " | ".join(["rfl"] * len(gates)) if gates else ""
        lines.extend([
            "def witC : Circuit :=",
            "  { gates := [",
            f"    {gate_list}",
            "  ],",
            f"    output := {out_wire} }}",
            "",
            "def of6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool",
            "  | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2",
            "  | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5",
            "",
            "theorem witC_eval : ∀ b0 b1 b2 b3 b4 b5 : Bool,",
            "    witC.eval (List.ofFn (of6 b0 b1 b2 b3 b4 b5)) = fn (of6 b0 b1 b2 b3 b4 b5) := by",
            "  decide +kernel",
            "",
            f"theorem upper : HasCircuitSize 6 fn {k} := by",
            "  refine ⟨witC, ?_, by decide, fun x => ?_⟩",
            "  · intro g hg",
            "    simp only [witC, List.mem_cons, List.not_mem_nil, or_false] at hg",
            f"    rcases hg with {rcases_pat} <;> exact ⟨by simp, by decide⟩",
            "  · have hx : x = of6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by",
            "      funext i; fin_cases i <;> rfl",
            "    rw [hx]",
            "    exact witC_eval (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)",
            "",
            f"theorem main_thm : HasCircuitSize 6 fn {k} ∧ ∀ t : ℕ, HasCircuitSize 6 fn t → {k} ≤ t :=",
            "  ⟨upper, lower⟩",
            "",
        ])

    lines.append(f"end {ns}")
    lines.append("")

    if gates is not None:
        lines.append(
            f"theorem {ns} : "
            f"PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({table} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) {k} ∧ "
            f"∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({table} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → {k} ≤ t :="
        )
        lines.append(f"  {ns}.main_thm")
        lines.append("")

    return "\n".join(lines)


def solve_lrat_linkn2(
    num: str,
    table: int,
    k: int,
    *,
    gates: list[list[int]] | None = None,
    out_dir: Path | None = None,
    rows: list[int] | None = None,
    tl: float = 60.0,
    seg_hints: int = 60000,
    seed: int = 2,
    cadical_bin: str | None = None,
    sat_only: bool = False,
) -> dict:
    """End-to-end LRAT LinkN2 solver for 6-input function `table` at target size `k` (UNSAT for s = k - 1)."""
    s = k - 1
    if rows is None:
        rows = list(range(64))
    t0 = time.monotonic()
    nvars, clauses = build_enc2_cnf(6, s, table, rows)
    cnf_time = time.monotonic() - t0

    with tempfile.TemporaryDirectory(prefix="lrat_linkn2_") as td:
        td_p = Path(td)
        cnf_path = td_p / f"u{num}_s{s}.cnf"
        lrat_path = td_p / f"u{num}_s{s}.lrat"
        write_dimacs(cnf_path, nvars, clauses)

        rc, sat_time, msg = run_cadical_lrat(
            cnf_path, lrat_path, cadical_bin=cadical_bin, timeout=tl, seed=seed, rup_only=False
        )
        info = {
            "num": num,
            "table": table,
            "k": k,
            "s": s,
            "rows": len(rows),
            "nvars": nvars,
            "nclauses": len(clauses),
            "cnf_time": round(cnf_time, 3),
            "sat_rc": rc,
            "sat_time": round(sat_time, 3),
            "sat_msg": msg,
        }
        if rc != 20:
            info["ok"] = False
            info["status"] = "SAT" if rc == 10 else ("TIMEOUT" if rc == -1 else f"ERR_{rc}")
            return info

        info["lrat_bytes"] = lrat_path.stat().st_size
        if sat_only:
            info["ok"] = True
            info["status"] = "UNSAT"
            return info

        t1 = time.monotonic()
        try:
            packed = trim_and_pack_lrat(clauses, lrat_path, seg_hints=seg_hints)
        except ValueError as exc:
            if "RAT hint" not in str(exc):
                raise
            # Retry with RUP-only CaDiCaL flags
            rc, sat_time2, msg = run_cadical_lrat(
                cnf_path, lrat_path, cadical_bin=cadical_bin, timeout=tl, seed=seed, rup_only=True
            )
            info["sat_time"] = round(sat_time + sat_time2, 3)
            info["rup_retry"] = True
            if rc != 20:
                info["ok"] = False
                info["status"] = "TIMEOUT" if rc == -1 else f"ERR_{rc}"
                return info
            packed = trim_and_pack_lrat(clauses, lrat_path, seg_hints=seg_hints)
        pack_time = time.monotonic() - t1

        lean_text = emit_lean(num, table, k, rows, packed, gates=gates)
        nb = len(lean_text.encode("utf-8"))
        info.update({
            "pack_time": round(pack_time, 3),
            "steps": packed["steps"],
            "hints": packed["hints"],
            "W": packed["W"],
            "segments": len(packed["seg_words"]),
            "lean_bytes": nb,
        })
        if nb >= MAX_BYTES:
            info["ok"] = False
            info["status"] = f"TOO_LARGE_{nb}"
            return info

        if out_dir is not None:
            out_dir.mkdir(parents=True, exist_ok=True)
            out_path = out_dir / f"V_meta_{num}__k{k}.lean"
            out_path.write_text(lean_text, encoding="utf-8", newline="\n")
            info["out_path"] = str(out_path)

        info["ok"] = True
        info["status"] = "OK"
        return info


def main() -> int:
    ap = argparse.ArgumentParser(description="LRAT-backed value6 solver via PEqualNP.Library.LRAT.LinkN2")
    ap.add_argument("N", help="Unit number (e.g. 129117)")
    ap.add_argument("T", type=int, help="64-bit truth table integer")
    ap.add_argument("k", type=int, help="Target circuit size (proves UNSAT for s = k - 1)")
    ap.add_argument("--gates", default=None, help="JSON string or path to circuit gates [[op,a,b],...]")
    ap.add_argument("--out", default=None, help="Output directory for V_meta_<N>__k<k>.lean")
    ap.add_argument("--tl", type=float, default=60.0, help="CaDiCaL time limit in seconds")
    ap.add_argument("--rows", default=None, help="Comma-separated row indices in 0..63 (default: all 64)")
    ap.add_argument("--seg", type=int, default=60000, help="Hints per segment (0 = single segment)")
    ap.add_argument("--seed", type=int, default=2, help="CaDiCaL random seed")
    ap.add_argument("--cadical", default=None, help="Path to cadical binary")
    ap.add_argument("--sat-only", action="store_true", help="Stop after CaDiCaL SAT/UNSAT check")
    args = ap.parse_args()

    gates = None
    if args.gates is not None:
        raw = json.loads(Path(args.gates).read_text(encoding="utf-8")) if os.path.exists(args.gates) else json.loads(args.gates)
        gates = raw["circuit"] if isinstance(raw, dict) else raw
        if len(gates) != args.k:
            print(f"FAIL: gate count {len(gates)} != k={args.k}", file=sys.stderr)
            return 1

    rows = [int(x) for x in args.rows.split(",") if x.strip()] if args.rows else None
    out_dir = Path(args.out) if args.out else None

    res = solve_lrat_linkn2(
        args.N,
        args.T,
        args.k,
        gates=gates,
        out_dir=out_dir,
        rows=rows,
        tl=args.tl,
        seg_hints=args.seg,
        seed=args.seed,
        cadical_bin=args.cadical,
        sat_only=args.sat_only,
    )
    print(json.dumps(res), file=sys.stderr)
    if res.get("ok"):
        if "out_path" in res:
            print(res["out_path"])
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
