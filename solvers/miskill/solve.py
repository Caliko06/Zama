#!/usr/bin/env python3
"""miskill.py <row.json> <out_dir>: 'Eight-vertex ...: MIS partial function needs more than 3 monotone ANDs' (refute) via the generic
two_deg3_kill lemma (template sol/templates/miskill_ref_head.lean = rival L-meta-137195 generic part, verbatim): certificate = adjacent a,b,
an MIS avoiding both, >=3 MIS containing a and >=3 containing b. Prints OK <path> k=0; exit 2 shape, 3 no certificate."""
import json, os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
HEAD = os.path.join(HERE, "templates", "miskill_ref_head.lean")
fs = lambda s: "{" + ", ".join(str(v) for v in range(8) if s >> v & 1) + "}"
def main():
    row = json.load(open(sys.argv[1])); row = (row.get("gaps") or row.get("checked") or [row])[0] if "statement" not in row else row
    st, mod = row["statement"], row["module"]; n = mod.rsplit("_", 1)[1]
    m = re.search(r"let adj : Fin 8 → Fin 8 → Prop := fun a b => (.*?); ∃ C : PEqualNP\.AndCount\.AndCountCircuit 8, C\.WellFormed ∧ C\.size ≤ 3 ∧", st, re.S)
    if not m or not st.lstrip().startswith("¬"): print("SKIP shape"); sys.exit(2)
    body = m[1]
    E = sorted({tuple(sorted((int(a), int(b)))) for a, b in re.findall(r"a\.val = (\d+) ∧ b\.val = (\d+)", body)})
    adj = {(a, b) for a, b in E} | {(b, a) for a, b in E}; M = []
    for s in range(256):
        I = [v for v in range(8) if s >> v & 1]
        if any((a, b) in adj for a in I for b in I): continue
        if all(any((u, a) in adj for a in I) for u in range(8) if u not in I): M.append(s)
    cert = None
    for a, b in E:
        Sa = [s for s in M if s >> a & 1]; Sb = [s for s in M if s >> b & 1]; I0 = [s for s in M if not s >> a & 1 and not s >> b & 1]
        if len(Sa) >= 3 and len(Sb) >= 3 and I0: cert = (a, b, I0[0], Sa[:3], Sb[:3]); break
    if not cert: print("FAIL no two_deg3 certificate"); sys.exit(3)
    a, b, I0, Sa, Sb = cert
    head = open(HEAD).read().replace("L_meta_137195", f"L_meta_{n}")
    fam = lambda k, v, S: f"""private def family{k} : Finset (Finset (Fin 8)) := {{{', '.join(fs(s) for s in S)}}}
private theorem members{k} : ∀ I ∈ family{k}, IsMIS graph I ∧ ({v} : Fin 8) ∈ I := by
  intro I hI
  simp only [family{k}, Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl
  all_goals unfold IsMIS
  all_goals decide
"""
    stmt_body = st.strip()
    tail = f"""private def adjacency (a b : Fin 8) : Prop := {body}
private instance : DecidableRel adjacency := fun _ _ => by unfold adjacency; infer_instance
private def graph : SimpleGraph (Fin 8) where
  Adj := adjacency
  symm := by constructor; decide
  loopless := by constructor; decide
private instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel adjacency)
private def outside : Finset (Fin 8) := {fs(I0)}
private theorem outsideMIS : IsMIS graph outside := by unfold IsMIS; decide
{fam('A', a, Sa)}{fam('B', b, Sb)}private theorem refutes (C : AndCountCircuit 8) (hs : C.size ≤ 3) (hf : Fits graph C) : False := by
  have bound := two_deg3_kill hf {a} {b} (by decide) outside outsideMIS (by decide) (by decide)
    familyA familyB membersA membersB (by decide) (by decide)
  omega
end PEqualNP.Outside.L_meta_{n}_aux
open PEqualNP.Outside.L_meta_{n}_aux in
theorem {mod} : {stmt_body} := by
  rintro ⟨C, _, hs, hf⟩
  exact refutes C hs hf
"""
    os.makedirs(sys.argv[2], exist_ok=True); path = os.path.join(sys.argv[2], f"L_meta_{n}.lean"); open(path, "w").write(head + tail)
    print(f"OK {path} k=0")
if __name__ == "__main__":
    main()
