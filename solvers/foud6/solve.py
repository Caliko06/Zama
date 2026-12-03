#!/usr/bin/env python3
"""Deterministic solver for 6x6 circuits (<=1 NOT, <=2 NOT, or unrestricted NOT).

Uses a rectangular-submatrix bitLane DAG (foud6 C++20 binary) paired with foud6_head.lean.
Contract: python3 solve.py <row.json> <out_dir>
Prints:   OK <lean_path> k=<k> dag=<n> nodes=<m>
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "foud6")
HEAD_PATH = os.path.join(HERE, "foud6_head.lean")


def extract_T_and_hint(raw_row: dict) -> tuple[str, int, int, int]:
    row = raw_row["gaps"][0] if isinstance(raw_row.get("gaps"), list) and raw_row["gaps"] else raw_row
    unit_id = row.get("id") or row.get("unit_id") or "L-meta-0"
    blob = "\n".join(str(row.get(k) or "") for k in ("template", "statement", "title", "prompt"))
    m = re.search(r"Nat\.testBit\s+(\d+)\s+\(6\s*\*", blob)
    if not m:
        m = re.search(r"table\s+(\d+)\s+needs", blob)
    if not m:
        raise ValueError("Could not extract 36-bit table integer T from row")
    T = int(m.group(1))
    vmax = row.get("value_max") or row.get("vmax") or row.get("k_ub") or 16
    m_not = re.search(r"notCount\s+C\s*≤\s*(\d+)", blob)
    if m_not:
        max_not = int(m_not.group(1))
    elif "at most two NOTs" in blob:
        max_not = 2
    elif "at most one NOT" in blob:
        max_not = 1
    else:
        max_not = 0  # unrestricted NOTs (FanInTwo + ReadsBack 12)
    return unit_id, T, int(vmax), max_not


def build_node_lean(
    idx: int,
    T: int,
    M: int,
    K: int,
    lanes: list[tuple[int, int]],
    dag_masks: list[int],
    is_last: bool,
) -> str:
    target = T & M
    ngoal = M ^ target
    pos = [b for b in range(36) if ((M >> b) & 1) and ((target >> b) & 1)]
    neg = [b for b in range(36) if ((M >> b) & 1) and not ((target >> b) & 1)]
    pairs = [(p, q) for p in pos for q in neg]
    m60 = (1 << len(pairs)) - 1

    # Packed 6-bit lanes (exact match to Lean packedGuard / packedBInit / packFlatA / packFlatB)
    guard = 0
    binit = 0
    for l_idx, (cid, lb) in enumerate(lanes):
        shift = 6 * l_idx
        guard += 32 << shift
        binit += (32 + K - lb) << shift

    lanes_lean = "[" + ",".join(f"({dag_masks[cid]},{lb})" for cid, lb in lanes) + "]"
    ball_expr = "ball_nil"
    for cid, _lb in reversed(lanes):
        ball_expr = f"(ball_cons sub_{cid} {ball_expr})"

    name = "main_refute" if is_last else f"sub_{idx}"
    m_expr = "CELL_FULL" if is_last else str(M)
    return (
        f"set_option maxRecDepth 100000 in\n"
        f"set_option maxHeartbeats 0 in\n"
        f"lemma {name} : SubRefute {m_expr} {K} :=\n"
        f"  prove_node (M:={M}) (target:={target}) (ngoal:={ngoal}) (m60:=0x{m60:x}) "
        f"(guard:={guard}) (binit:={binit}) (K:={K}) (lanes:={lanes_lean}) "
        f"{ball_expr} (by decide +kernel)"
    )


def emit_lean(uid: str, T: int, data: dict, max_not: int = 1) -> str:
    with open(HEAD_PATH, encoding="utf-8") as f:
        head = f.read()
    if max_not == 0:
        head = head.replace("import PEqualNP.Defs.NotBracket\n", "")
    head = head.replace("__UID__", uid).replace("__T__", str(T))

    dag = data["dag"]
    dag_masks = [int(nd["M"]) for nd in dag]
    K = int(data["K"])
    k = int(data["k"])

    parts = [head]
    for i, nd in enumerate(dag):
        parts.append(
            build_node_lean(
                i,
                T,
                int(nd["M"]),
                int(nd["K"]),
                [(int(c), int(lb)) for c, lb in nd["lanes"]],
                dag_masks,
                is_last=(i == len(dag) - 1),
            )
        )

    op_names = {0: "GateOp.and", 1: "GateOp.or", 2: "GateOp.not"}
    gate_lines = []
    for op, a, b in data["gates"]:
        if op == 2:
            gate_lines.append(f"      ⟨{op_names[op]}, [{a}]⟩")
        else:
            gate_lines.append(f"      ⟨{op_names[op]}, [{a}, {b}]⟩")
    gates_body = ",\n".join(gate_lines)
    if gates_body:
        gates_body = gates_body.lstrip()

    tail = f"""
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ {K})
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => ({T} : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

section Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[{gates_body}], {int(data["out_wire"])}⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
"""
    if max_not > 0:
        tail += f"""
lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ {max_not} := by decide
"""
    tail += f"""
end Wit
end PEqualNP.Outside.{uid}_aux
"""
    if max_not > 0:
        tail += f"""
theorem PEqualNP.Outside.{uid} : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ {max_not} ∧
  C.size ≤ {k} ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ {max_not} →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C →
  {k} ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.{uid}_aux.wit, PEqualNP.Outside.{uid}_aux.legal, PEqualNP.Outside.{uid}_aux.earlier, PEqualNP.Outside.{uid}_aux.oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ _ hr
  by_contra hlt
  exact PEqualNP.Outside.{uid}_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
"""
    else:
        tail += f"""
theorem PEqualNP.Outside.{uid} : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ {k} ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C →
  {k} ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.{uid}_aux.wit, PEqualNP.Outside.{uid}_aux.legal, PEqualNP.Outside.{uid}_aux.earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.{uid}_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) hr
"""
    parts.append(tail)
    return "\n".join(parts)


def _run_cascade_fallback(script_name: str, row_path: str, out_dir: str) -> bool:
    script = os.path.join(HERE, script_name)
    if not os.path.isfile(script):
        return False
    proc = subprocess.run(
        [sys.executable, script, row_path, out_dir],
        capture_output=True,
        text=True,
        timeout=90,
    )
    if proc.returncode == 0 and proc.stdout.strip().startswith("OK "):
        print(proc.stdout.strip())
        return True
    if proc.stderr.strip():
        print(f"[{script_name}] {proc.stderr.strip()[-200:]}", file=sys.stderr)
    return False


def main() -> None:
    if len(sys.argv) < 3:
        print("usage: solve.py <row.json> <out_dir>", file=sys.stderr)
        sys.exit(2)
    row_path = sys.argv[1]
    with open(row_path, encoding="utf-8") as f:
        row = json.load(f)
    out_dir = sys.argv[2]
    os.makedirs(out_dir, exist_ok=True)
    budget = os.environ.get("FOUD6_BUDGET", "25")

    unit_id, T, k_hint, max_not = extract_T_and_hint(row)
    primary_ok = False
    try:
        proc = subprocess.run(
            [BIN, str(T), str(k_hint), str(budget), str(max_not)],
            capture_output=True,
            text=True,
            timeout=int(float(budget)) + 15,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            data = json.loads(proc.stdout.strip())
            max_nodes = int(os.environ.get("FOUD6_MAX_NODES", "0"))
            if data.get("ok") and not (max_nodes > 0 and int(data.get("search_nodes", 0)) > max_nodes):
                num = re.sub(r"^L-", "", unit_id).replace("-", "_")
                k = int(data["k"])
                uid = f"V_{num}__k{k}"
                out_path = os.path.join(out_dir, f"{uid}.lean")
                lean_src = emit_lean(uid, T, data, max_not=max_not)
                if len(lean_src.encode("utf-8")) < 524288:
                    with open(out_path, "w", encoding="utf-8") as f:
                        f.write(lean_src)
                    print(f"OK {out_path} k={k} dag={data['dag_len']} nodes={data['search_nodes']}")
                    primary_ok = True
        else:
            if proc.stderr.strip():
                print(proc.stderr.strip()[:240], file=sys.stderr)
    except (subprocess.TimeoutExpired, json.JSONDecodeError, OSError) as exc:
        print(f"[foud6] primary failed: {exc}", file=sys.stderr)

    if primary_ok:
        return

    # Cascade 2: exact noptNB + root-splitting (<=1 NOT only)
    if max_not == 1 and os.path.isfile(os.path.join(HERE, "foud6nb")):
        if _run_cascade_fallback("foud6nb_emit.py", row_path, out_dir):
            return

    # Cascade 3: rootFree_split cascade (<=1 NOT, <=2 NOT, or unrestricted NOT)
    if os.path.isfile(os.path.join(HERE, "foud6split")):
        if _run_cascade_fallback("foud6split_emit.py", row_path, out_dir):
            return

    sys.exit(1)


if __name__ == "__main__":
    main()
