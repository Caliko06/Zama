#!/usr/bin/env python3
"""mono6lb.py <row.json> <out_dir>: wave c5c0a469a0 (2026-12-03), "Prove a L-gate lower bound for six-by-six table T
with monotone AND/OR gates":  ∀ C, Monotone2 C → ReadsBack 12 C → Represents T C → L ≤ C.size.

Same certificate as valuegen_sixl (templates/six_livel.lean, LiveL + gkey + imp_of_chk DAG) built by ra/mono6lb,
the lower-bound-only fork of ra/six_livel (target L instead of a CGP upper bound, no witness).
Emits Imp FULL L, then no_rep (L-1). Prints `OK <path> k=0`.
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "ra", "mono6lb")
FF_HEX = "0x" + "f" * 95
ST = re.compile(r"^\(∀ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.Monotone2 C → "
                r"PEqualNP\.MetaComplexity\.NestedCover\.ReadsBack 12 C → PEqualNP\.Represents\.Represents "
                r"\(fun \(i j : Fin 6\) => Nat\.testBit (\d+) \(6 \* i\.val \+ j\.val\)\) C → (\d+) ≤ C\.size\)$")


def hm(hx):
    return "FF" if hx.lower() == FF_HEX else hx


def rcases_proof(lemmas, pre):
    if not lemmas:
        return "(by intro e h; cases h)"
    rc = " | ".join(["rfl"] * len(lemmas))
    exs = "; ".join(f"exact {x}" for x in lemmas)
    return f"(by intro {pre} h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with {rc}; {exs})"


def main() -> int:
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        uid = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next(g for g in row["gaps"] if not uid or g["id"] == uid[1])
    st = " ".join(row["statement"].split()).replace("(i : Fin 6) (j : Fin 6)", "(i j : Fin 6)")
    m = ST.match(st)
    if not m:
        print("SKIP: not a monotone six-by-six lower bound", file=sys.stderr); return 2
    T, L = int(m[1]), int(m[2])
    if L <= 0:
        print("FAIL trivial bound not handled", file=sys.stderr); return 3
    tlim = os.environ.get("MONO6LB_T", "25")
    p = subprocess.run([BIN, str(T), str(L), tlim], capture_output=True, text=True, timeout=float(tlim) + 20)
    if p.returncode != 0:
        print("FAIL mono6lb", p.returncode, (p.stdout + p.stderr)[-200:], file=sys.stderr); return 3
    lines = p.stdout.splitlines()
    if not lines or lines[0].split() != ["k", str(L)]:
        print("FAIL bad engine output", lines[:2], file=sys.stderr); return 3
    n_nodes = int(lines[1].split()[1])
    idx, nodes = 2, []
    for i in range(n_nodes):
        ps = lines[idx].split(); idx += 1
        assert ps[0] == "node" and int(ps[1]) == i
        nq = int(ps[4])
        q_ids = [int(x) for x in ps[5:5 + nq]]
        nch = int(lines[idx].split()[1]); idx += 1
        chunks = []
        for _ in range(nch):
            h1, h2, ph2 = lines[idx].split(); idx += 1
            chunks.append((hm(h1), hm(h2), int(ph2)))
        nodes.append((ps[2], int(ps[3]), q_ids, chunks))
    if nodes[-1][1] != L:
        print(f"FAIL top node L={nodes[-1][1]} != {L}", file=sys.stderr); return 4

    name = row["module"].rsplit(".", 1)[1]
    aux = f"{name}_aux"
    tmpl = open(os.path.join(HERE, "templates", "six_livel.lean")).read()
    tmpl = tmpl.replace("__UID__", aux).replace("__T__", str(T))
    tmpl = re.sub(r"\A(?:import [^\n]*\n)+", "".join(f"import {i}\n" for i in row["imports"]), tmpl)
    parts = [tmpl, "\n"]
    for i, (mz, Li, q_ids, chunks) in enumerate(nodes):
        K = Li - 1
        q_str = "[" + ", ".join(f"({nodes[q][0]}, {nodes[q][1]})" for q in q_ids) + "]"
        m_str = "[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in chunks) + "]"
        for ci, (a, b, c) in enumerate(chunks):
            parts.append(f"set_option maxRecDepth 32000 in\nset_option maxHeartbeats 0 in\n"
                         f"theorem p_{i}_s{ci} : chk {q_str} {mz} {K} {a} {b} {c} = false := by\n  decide +kernel\n\n")
        qp = rcases_proof([f"p_{q}" for q in q_ids], "e")
        if len(chunks) == 1:
            mp = (f"(by intro p h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; "
                  f"rw [h]; exact p_{i}_s0)")
        else:
            mp = rcases_proof([f"p_{i}_s{ci}" for ci in range(len(chunks))], "p")
        parts.append(f"set_option maxRecDepth 32000 in\ntheorem p_{i} : Imp {mz} {Li} :=\n"
                     f"  imp_of_chk (Q := {q_str}) (M := {m_str}) (by decide) (by decide) (by decide)\n"
                     f"    {qp}\n    (by decide)\n    {mp}\n\n")
    last = n_nodes - 1
    if int(nodes[last][0], 16) == 0xfffffffff:
        parts.append(f"theorem p_full : Imp 0xfffffffff {L} := p_{last}\n\n")
    else:
        parts.append(f"theorem p_full : Imp 0xfffffffff {L} :=\n  imp_inherit (by decide) (by decide) (by decide) p_{last}\n\n")
    parts.append(f"theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,\n"
                 f"    PEqualNP.MetaComplexity.Monotone2 C ∧\n    C.size ≤ {L - 1} ∧\n"
                 f"    PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => T.testBit (6 * u.val + v.val)) C) :=\n"
                 f"  no_rep {L - 1} p_full\n\nend PEqualNP.Outside.{aux}\n\n")
    parts.append(f"theorem {row['module']} : {row['statement'].strip()} :=\n"
                 f"  fun C h1 _ h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h =>\n"
                 f"    PEqualNP.Outside.{aux}.no_smaller ⟨C, h1, h, h3⟩)\n")
    lean = "".join(parts)
    if len(lean.encode()) >= 512 * 1024:
        print(f"FAIL size {len(lean.encode())}", file=sys.stderr); return 5
    os.makedirs(out, exist_ok=True)
    path = os.path.join(os.path.abspath(out), os.path.basename(row["file"]))
    open(path, "w").write(lean)
    print(f"OK {path} k=0 dag={n_nodes}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
