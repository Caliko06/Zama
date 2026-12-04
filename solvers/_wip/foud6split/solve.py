#!/usr/bin/env python3
"""Generator for foud6_anynot, foud6_2not, and foud6 (6x6) using rootFree_split cascade.
Contract: python3 foud6splitgen.py <row.json> <out_dir>
Prints:   OK <lean_path> k=<k>
"""
from __future__ import annotations
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "ra", "foud6split")
HEAD_PATH = os.path.join(HERE, "templates", "foud6split_head.lean")

CELL_FULL = (1 << 36) - 1
INP_ALL = [
    63, 4032, 258048, 16515072, 1056964608, 67645734912,
    1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040,
]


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
        max_not = 0
    return unit_id, T, int(vmax), max_not


def calc_params(T: int, M: int, K: int, lanes: list[tuple[int, int]]):
    target = T & M
    ngoal = M ^ target
    pos = [b for b in range(36) if ((M >> b) & 1) and ((target >> b) & 1)]
    neg = [b for b in range(36) if ((M >> b) & 1) and not ((target >> b) & 1)]
    m60 = (1 << (len(pos) * len(neg))) - 1
    guard = 0
    binit = 0
    for l_idx, (_cid, lb) in enumerate(lanes):
        shift = 6 * l_idx
        guard += 32 << shift
        binit += (32 + K - lb) << shift
    return target, ngoal, m60, guard, binit


def ref_sub(cid: int, cam: int, target_am: int) -> str:
    if cam == target_am:
        return f"s{cid}"
    if cam == 4095:
        return f"(fF {target_am} s{cid})"
    return f"(fM (by decide +kernel) s{cid})"


def emit_lean(uid: str, T: int, data: dict, max_not: int) -> str:
    head = open(HEAD_PATH).read()
    if max_not == 0:
        head = head.replace("import PEqualNP.Defs.NotBracket\n", "")
    head = head.replace("__UID__", uid).replace("__T__", str(T))

    dag = data["dag"]
    cascade = data["cascade"]
    K = int(data["K"])
    k = int(data["k"])

    parts = [
        head,
        "section ProofNodes",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "abbrev pS (M t n m g b K : ℕ) (ls : List (ℕ × ℕ)) (A : List ℕ) := @prove_submatAS M t n m g b K ls A",
        "abbrev pRF (M t n m g b K : ℕ) (ls : List (ℕ × ℕ)) (A req : List ℕ) := @prove_rootFreeS M t n m g b K ls A req",
        "abbrev fF (am : ℕ) {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefuteFrom M (inpA am) k := subRefuteFrom_of_full am (subRefute_of_all h)",
        "abbrev fM {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true) (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h h'",
    ]

    for i, nd in enumerate(dag):
        M = int(nd["M"])
        am = int(nd.get("am", 4095))
        nK = int(nd["K"])
        a_expr = "INP_ALL" if am == 4095 else f"(inpA {am})"
        if nd.get("is_split"):
            w = int(nd["split_w"])
            lcid = int(nd["split_lane_id"])
            dcid = int(nd["split_drop_id"])
            lb = int(dag[lcid]["K"]) + 1
            lane_m = int(dag[lcid]["M"])
            cam = int(dag[lcid].get("am", 4095))
            am2 = am ^ (1 << w)
            target, ngoal, m60, guard, binit = calc_params(T, M, nK, [(lcid, lb)])
            ref_l = ref_sub(lcid, cam, am)
            parts.append(
                f"lemma sy{i} : RootFree {M} {a_expr} {nK} [{INP_ALL[w]}] := "
                f"pRF {M} {target} {ngoal} 0x{m60:x} {guard} {binit} {nK} [({lane_m},{lb})] {a_expr} [{INP_ALL[w]}] "
                f"(by decide +kernel) (bc {ref_l} ball_nil) (by decide +kernel)"
            )
            parts.append(
                f"lemma s{i} : SubRefuteFrom {M} {a_expr} {nK} := "
                f"subRefuteFrom_of_rootFree (rootFree_split {INP_ALL[w]} (A' := inpA {am2}) (by decide +kernel) "
                f"(rootFree_of_subRefuteFrom [] s{dcid}) sy{i})"
            )
            continue
        lanes = [(int(c), int(lb)) for c, lb in nd["lanes"]]
        target, ngoal, m60, guard, binit = calc_params(T, M, nK, lanes)
        lanes_lean = "[" + ",".join(f"({int(dag[cid]['M'])},{lb})" for cid, lb in lanes) + "]"
        ball_expr = "ball_nil"
        for cid, _lb in reversed(lanes):
            ball_expr = f"(bc {ref_sub(cid, int(dag[cid].get('am', 4095)), am)} {ball_expr})"
        parts.append(
            f"lemma s{i} : SubRefuteFrom {M} {a_expr} {nK} := "
            f"pS {M} {target} {ngoal} 0x{m60:x} {guard} {binit} {nK} {lanes_lean} {a_expr} "
            f"(by decide +kernel) {ball_expr} (by decide +kernel)"
        )

    # Emit cascade y0 .. y_{m-1} (each 0 search nodes!)
    target_full = T & CELL_FULL
    ngoal_full = CELL_FULL ^ target_full
    pos_n = bin(target_full).count("1")
    m60_full = (1 << (pos_n * (36 - pos_n))) - 1

    for i, st in enumerate(cascade):
        am = int(st["am"])
        w = int(st["w"])
        if "lanes" in st:
            lanes = [(int(c), int(lb)) for c, lb in st["lanes"]]
        else:
            lanes = [(int(st["lane_id"]), int(st["lb"]))]
        a_expr = "INP_ALL" if am == 4095 else f"(inpA {am})"
        req_expr = "[]" if w < 0 else f"[{INP_ALL[w]}]"
        _t, _ng, _m60, guard, binit = calc_params(T, CELL_FULL, K, lanes)
        lanes_lean = "[" + ",".join(f"({int(dag[cid]['M'])},{lb})" for cid, lb in lanes) + "]"
        ball_expr = "ball_nil"
        for cid, _lb in reversed(lanes):
            ball_expr = f"(bc {ref_sub(cid, int(dag[cid].get('am', 4095)), am)} {ball_expr})"
        parts.append(
            f"lemma y{i} : RootFree {CELL_FULL} {a_expr} {K} {req_expr} := "
            f"pRF {CELL_FULL} {target_full} {ngoal_full} 0x{m60_full:x} {guard} {binit} {K} "
            f"{lanes_lean} {a_expr} {req_expr} (by decide +kernel) {ball_expr} (by decide +kernel)"
        )

    # Fold rootFree_split from leaf backwards
    expr = f"y{len(cascade) - 1}"
    for i in range(len(cascade) - 2, -1, -1):
        w = int(cascade[i]["w"])
        next_am = int(cascade[i + 1]["am"])
        expr = f"(rootFree_split {INP_ALL[w]} (A' := inpA {next_am}) (by decide +kernel) {expr} y{i})"

    parts.append(f"lemma main_refute : SubRefute {CELL_FULL} {K} := subRefute_of_all (subRefuteFrom_of_rootFree {expr})")
    parts.append("end ProofNodes")

    op_names = {0: ".and", 1: ".or", 2: ".not"}
    gate_strs = []
    for op, a, b in data["gates"]:
        if op == 2:
            gate_strs.append(f"⟨{op_names[op]}, [{a}]⟩")
        else:
            gate_strs.append(f"⟨{op_names[op]}, [{a}, {b}]⟩")
    gates_body = ", ".join(gate_strs)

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

def wit : Circuit := ⟨[{gates_body}], {int(data["out_wire"])}⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
"""
    if max_not > 0:
        tail += f"lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ {max_not} := by decide\n"
    tail += f"end Wit\nend PEqualNP.Outside.{uid}_aux\n"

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
  exact PEqualNP.Outside.{uid}_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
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
  exact PEqualNP.Outside.{uid}_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
"""
    parts.append(tail)
    return "\n".join(parts)


def main():
    if len(sys.argv) < 3:
        print("usage: foud6splitgen.py <row.json> <out_dir>", file=sys.stderr)
        sys.exit(2)
    row = json.load(open(sys.argv[1]))
    out_dir = sys.argv[2]
    os.makedirs(out_dir, exist_ok=True)
    budget = os.environ.get("FOUD6SPLIT_BUDGET", "25")

    unit_id, T, k_hint, max_not = extract_T_and_hint(row)
    proc = subprocess.run(
        [BIN, str(T), str(k_hint), str(budget), str(max_not)],
        capture_output=True, text=True, timeout=int(float(budget)) + 15
    )
    if proc.returncode != 0:
        print(proc.stderr.strip(), file=sys.stderr)
        print(proc.stdout.strip(), file=sys.stderr)
        sys.exit(1)
    data = json.loads(proc.stdout.strip())
    if not data.get("ok"):
        print(json.dumps(data), file=sys.stderr)
        sys.exit(1)

    max_nodes = int(os.environ.get("FOUD6SPLIT_MAX_NODES", "60000"))
    if max_nodes > 0 and int(data.get("search_nodes", 0)) > max_nodes:
        print(f"SKIP: search_nodes={data['search_nodes']} > FOUD6SPLIT_MAX_NODES={max_nodes}", file=sys.stderr)
        sys.exit(1)

    num = re.sub(r"^L-", "", unit_id).replace("-", "_")
    k = int(data["k"])
    uid = f"V_{num}__k{k}"
    out_path = os.path.join(out_dir, f"{uid}.lean")
    lean_src = emit_lean(uid, T, data, max_not=max_not)
    if len(lean_src.encode("utf-8")) >= 524288:
        print(f"SKIP: lean file {len(lean_src)} bytes >= 524288", file=sys.stderr)
        sys.exit(1)
    with open(out_path, "w") as f:
        f.write(lean_src)
    print(f"OK {out_path} k={k} dag={data['dag_len']} casc={data['cascade_len']} nodes={data['search_nodes']}")


if __name__ == "__main__":
    main()
