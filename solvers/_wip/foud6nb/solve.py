#!/usr/bin/env python3
"""Generator for foud6 (6x6 <= 1 NOT) using exact noptNB (SubRefuteFromNB + RootFreeNB).
Contract: python3 foud6nbgen.py <row.json> <out_dir>
Prints:   OK <lean_path> k=<k>
"""
from __future__ import annotations
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "ra", "foud6nb")
HEAD_PATH = os.path.join(HERE, "templates", "foud6nb_head.lean")

CELL_FULL = (1 << 36) - 1


def extract_T_and_hint(raw_row: dict) -> tuple[str, int, int]:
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
    return unit_id, T, int(vmax)


def calc_node_params(T: int, M: int, K: int, lanes: list[tuple[int, int]]):
    target = T & M
    ngoal = M ^ target
    pos = [b for b in range(36) if ((M >> b) & 1) and ((target >> b) & 1)]
    neg = [b for b in range(36) if ((M >> b) & 1) and not ((target >> b) & 1)]
    npairs = len(pos) * len(neg)
    m60 = (1 << npairs) - 1
    guard = 0
    binit = 0
    for l_idx, (_cid, lb) in enumerate(lanes):
        shift = 6 * l_idx
        guard += 32 << shift
        binit += (32 + K - lb) << shift
    return target, ngoal, m60, guard, binit


def build_sub_lean(idx: int, T: int, M: int, am: int, K: int, lanes: list[tuple[int, int]],
                   dag: list[dict]) -> str:
    target, ngoal, m60, guard, binit = calc_node_params(T, M, K, lanes)
    lanes_lean = "[" + ",".join(f"({int(dag[cid]['M'])},{lb})" for cid, lb in lanes) + "]"
    a_expr = "INP_ALL" if am == 4095 else f"(inpA {am})"

    ball_expr = "ball_nil"
    for cid, _lb in reversed(lanes):
        cam = int(dag[cid].get("am", 4095))
        if cam == am:
            ref = f"s{cid}"
        elif cam == 4095:
            ref = f"(fF {am} s{cid})"
        else:
            ref = f"(fM (by decide +kernel) s{cid})"
        ball_expr = f"(bc {ref} {ball_expr})"

    return (
        f"lemma s{idx} : SubRefuteFromNB {M} {a_expr} {K} := "
        f"pS {M} {target} {ngoal} 0x{m60:x} {guard} {binit} {K} {lanes_lean} {a_expr} "
        f"(by decide +kernel) {ball_expr} (by decide +kernel)"
    )


def build_root_lean(am: int, T: int, K: int, lanes: list[tuple[int, int]], dag: list[dict]) -> str:
    M = CELL_FULL
    target, ngoal, m60, guard, binit = calc_node_params(T, M, K, lanes)
    lanes_lean = "[" + ",".join(f"({int(dag[cid]['M'])},{lb})" for cid, lb in lanes) + "]"
    a_expr = f"(inpA {am})"

    ball_expr = "ball_nil"
    for cid, _lb in reversed(lanes):
        cam = int(dag[cid].get("am", 4095))
        if cam == am:
            ref = f"s{cid}"
        elif cam == 4095:
            ref = f"(fF {am} s{cid})"
        else:
            ref = f"(fM (by decide +kernel) s{cid})"
        ball_expr = f"(bc {ref} {ball_expr})"

    return (
        f"lemma tM{am} : RootFreeNB {CELL_FULL} {a_expr} {K} {a_expr} := "
        f"pR {CELL_FULL} {target} {ngoal} 0x{m60:x} {guard} {binit} {K} {lanes_lean} {a_expr} "
        f"(by decide +kernel) {ball_expr} (by decide +kernel)"
    )


def emit_lean(uid: str, T: int, data: dict) -> str:
    head = open(HEAD_PATH).read()
    head = head.replace("__UID__", uid).replace("__T__", str(T))

    dag = data["dag"]
    K = int(data["K"])
    k = int(data["k"])
    use_split = bool(data.get("use_split", False))

    parts = [
        head,
        "section ProofNodes",
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0",
        "abbrev pS (M t n m g b K : ℕ) (ls : List (ℕ × ℕ)) (A : List ℕ) := @prove_submatASNB M t n m g b K ls A",
        "abbrev pR (M t n m g b K : ℕ) (ls : List (ℕ × ℕ)) (A : List ℕ) := @prove_rootFreeExactNB M t n m g b K ls A",
        "abbrev fF (am : ℕ) {M k : ℕ} (h : SubRefuteFromNB M INP_ALL k) : SubRefuteFromNB M (inpA am) k := subRefuteFromNB_of_full am (subRefuteNB_of_all h)",
        "abbrev fM {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true) (h' : SubRefuteFromNB M A' k) : SubRefuteFromNB M A k := subRefuteFromNB_mono h h'",
    ]
    for i, nd in enumerate(dag):
        parts.append(build_sub_lean(
            i, T, int(nd["M"]), int(nd.get("am", 4095)), int(nd["K"]),
            [(int(c), int(lb)) for c, lb in nd["lanes"]], dag
        ))

    if use_split:
        roots = data["roots"]
        for rn in roots:
            parts.append(build_root_lean(
                int(rn["am"]), T, int(rn["K"]),
                [(int(c), int(lb)) for c, lb in rn["lanes"]], dag
            ))
        ams = [int(rn["am"]) for rn in roots]
        target = T & CELL_FULL
        ngoal = CELL_FULL ^ target
        pos_n = bin(target).count("1")
        neg_n = 36 - pos_n
        m60_full = (1 << (pos_n * neg_n)) - 1
        am_list = ",".join(str(m) for m in ams)
        ev_expr = "ball_nil"
        for m in reversed(ams):
            ev_expr = f"(bc (P := RF) tM{m} {ev_expr})"
        parts.append(f"""
abbrev RF (m : ℕ) : Prop := RootFreeNB {CELL_FULL} (inpA m) {K} (inpA m)
abbrev allMasks : List ℕ := [{am_list}]
abbrev allRootW : List W := mkInpwA {CELL_FULL} {target} [] INP_ALL
abbrev validRoots : List (List W) := allRootW.sublists.filter (fun l => reqIn {CELL_FULL} [] l && okRoot 0x{m60_full:x} 0 0 {K} l)
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x {CELL_FULL} == x) && (x != 0) && (x != {CELL_FULL})) = true := by decide +kernel
theorem fullRootImpossible {{m : ℕ}} (h : RF m) (zs : List ℕ)
    (hk : zs.length ≤ {K}) :
    ¬livePorNB (bopM {CELL_FULL}) (uopM {CELL_FULL}) {target} true 0 zs (inpA m).toFinset := by
  have valid {{x : ℕ}} (hx : x ∈ inpA m) : x &&& {CELL_FULL} = x ∧ x ≠ 0 ∧ x ≠ {CELL_FULL} := by
    have hp := List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

theorem fullRefute
    (every : ∀ m ∈ allMasks, RF m) : SubRefuteNB {CELL_FULL} {K} := by
  apply subRefuteNB_of_all
  apply subRefuteFromNB_of_rootFreeNB
  have chk : checkNodeS {CELL_FULL} {target} {ngoal} 0x{m60_full:x} 0 0 {K} [] = true := by decide +kernel
  apply coverByRootsNB (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
lemma main_refute : SubRefuteNB {CELL_FULL} {K} := fullRefute {ev_expr}
end ProofNodes
""")
    else:
        last_idx = len(dag) - 1
        parts.append(f"lemma main_refute : SubRefuteNB {CELL_FULL} {K} := subRefuteNB_of_all s{last_idx}\nend ProofNodes")

    op_names = {0: ".and", 1: ".or", 2: ".not"}
    gate_strs = []
    for op, a, b in data["gates"]:
        if op == 2:
            gate_strs.append(f"⟨{op_names[op]}, [{a}]⟩")
        else:
            gate_strs.append(f"⟨{op_names[op]}, [{a}, {b}]⟩")
    gates_body = ", ".join(gate_strs)

    tail = f"""
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hnc : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ {K})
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
  have hnc' : (C.gates.filter isNotGate).length ≤ (if true then 1 else 0) := by
    rw [← notCount_eq_isNotGate C]
    exact hnc
  have hb := buildNB_mono (to_buildNB C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 true 12 X_FULL (avM CELL_FULL) hnc' hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hnc : PEqualNP.NotBracket.notCount C ≤ 1)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      ({T} : ℕ).testBit (6 * u.val + v.val)) C) : {k} ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.{uid}_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hnc (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[{gates_body}], {int(data["out_wire"])}⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
end PEqualNP.Outside.{uid}_aux

open PEqualNP.Outside.{uid}_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.{uid} : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ {k} ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C →
  {k} ≤ C.size) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_, ?_⟩, fun C hb hrb hnc hr => lower C hb hrb hnc hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
"""
    parts.append(tail)
    return "\n".join(parts)


def main():
    if len(sys.argv) < 3:
        print("usage: foud6nbgen.py <row.json> <out_dir>", file=sys.stderr)
        sys.exit(2)
    row = json.load(open(sys.argv[1]))
    out_dir = sys.argv[2]
    os.makedirs(out_dir, exist_ok=True)
    budget = os.environ.get("FOUD6NB_BUDGET", "30")

    unit_id, T, k_hint = extract_T_and_hint(row)
    proc = subprocess.run(
        [BIN, str(T), str(k_hint), str(budget)],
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

    max_nodes = int(os.environ.get("FOUD6NB_MAX_NODES", "0"))
    if max_nodes > 0 and int(data.get("search_nodes", 0)) > max_nodes:
        print(f"SKIP: search_nodes={data['search_nodes']} > FOUD6NB_MAX_NODES={max_nodes}", file=sys.stderr)
        sys.exit(1)

    num = re.sub(r"^L-", "", unit_id).replace("-", "_")
    k = int(data["k"])
    uid = f"V_{num}__k{k}"
    out_path = os.path.join(out_dir, f"{uid}.lean")
    lean_src = emit_lean(uid, T, data)
    if len(lean_src.encode("utf-8")) >= 524288:
        print(f"SKIP: lean file {len(lean_src)} bytes >= 524288", file=sys.stderr)
        sys.exit(1)
    with open(out_path, "w") as f:
        f.write(lean_src)
    print(f"OK {out_path} k={k} dag={data['dag_len']} roots={data['roots_len']} nodes={data['search_nodes']}")


if __name__ == "__main__":
    main()
