"""ROW.json OUTDIR -> V_meta_<N>__k<k>.lean, 6x6 monotone one-active-row-and-column value family.
Uses LiveL + gkey + imp_of_chk bottom-up rectangular-submatrix DAG via sol/ra/six_livel.
Prints 'OK <path> k=<k>'."""
import sys, os, re, json, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
FF_HEX = "0x" + "f" * 95


def fmt_hmask(hx):
    return "FF" if hx.lower() == FF_HEX else hx


def main():
    row = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    if "gaps" in row:
        uid_m = re.search(r"(L-meta-\d+)", os.path.basename(sys.argv[1]))[1]
        row = next(g for g in row["gaps"] if g["id"] == uid_m)
    N = int(re.search(r"(\d+)$", row["id"])[1])
    title = row["title"]
    assert title.startswith("Six-by-six table "), f"other family: {title}"
    T = int(re.search(r"table (\d+)", title)[1])
    vmax = int(row.get("value_max") or 20)

    tlim = os.environ.get("SIXL_T", "25")
    r = subprocess.run(
        [os.path.join(HERE, "six_livel"), str(T), str(vmax), tlim],
        capture_output=True, text=True
    )
    if r.returncode != 0:
        print("FAIL six_livel", r.returncode, (r.stdout + r.stderr)[-200:], file=sys.stderr)
        sys.exit(3)

    lines = r.stdout.splitlines()
    assert lines[0].startswith("k "), f"bad output: {lines[:3]}"
    k = int(lines[0].split()[1])
    gates = [lines[1 + i].split() for i in range(k)]

    # Verify witness circuit on all 36 inputs
    in36 = [0] * 12
    for i in range(6):
        in36[i] = 0x3f << (6 * i)
        in36[6 + i] = 0x41041041 << i
    vals = list(in36)
    for op, a, b in gates:
        va, vb = vals[int(a)], vals[int(b)]
        vals.append((va & vb) if op == "and" else (va | vb))
    assert vals[-1] == T and len(gates) == k, "witness eval mismatch"

    idx = 1 + k
    dag_hdr = lines[idx].split()
    assert dag_hdr[0] == "dag", f"expected dag, got {lines[idx]}"
    n_nodes = int(dag_hdr[1])
    idx += 1

    nodes = []
    for i in range(n_nodes):
        parts = lines[idx].split()
        assert parts[0] == "node" and int(parts[1]) == i
        mz_hex = parts[2]
        L = int(parts[3])
        nq = int(parts[4])
        q_ids = [int(parts[5 + j]) for j in range(nq)]
        idx += 1
        ch_hdr = lines[idx].split()
        assert ch_hdr[0] == "chunks"
        nch = int(ch_hdr[1])
        idx += 1
        chunks = []
        for _ in range(nch):
            h1, h2, ph2 = lines[idx].split()
            chunks.append((fmt_hmask(h1), fmt_hmask(h2), int(ph2)))
            idx += 1
        nodes.append((mz_hex, L, q_ids, chunks))

    assert nodes[-1][1] == k, f"top node L={nodes[-1][1]} != k={k}"

    uid = f"V_meta_{N}__k{k}"
    tmpl_path = os.path.join(HERE, "six_livel.lean")
    tmpl = open(tmpl_path).read()
    out_parts = [tmpl.replace("__UID__", uid).replace("__T__", str(T)), "\n"]

    for i, (mz_hex, L, q_ids, chunks) in enumerate(nodes):
        K = L - 1
        q_str = "[" + ", ".join(f"({nodes[q][0]}, {nodes[q][1]})" for q in q_ids) + "]"
        m_str = "[" + ", ".join(f"({h1}, {h2}, {ph2})" for h1, h2, ph2 in chunks) + "]"

        for ci, (h1, h2, ph2) in enumerate(chunks):
            out_parts.append(
                f"set_option maxRecDepth 32000 in\n"
                f"set_option maxHeartbeats 0 in\n"
                f"theorem p_{i}_s{ci} : chk {q_str} {mz_hex} {K} {h1} {h2} {ph2} = false := by\n"
                f"  decide +kernel\n\n"
            )

        if not q_ids:
            q_proof = "(by intro e h; cases h)"
        elif len(q_ids) == 1:
            q_proof = (
                f"(by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; "
                f"rcases h with rfl; exact p_{q_ids[0]})"
            )
        else:
            rc = " | ".join(["rfl"] * len(q_ids))
            exs = "; ".join(f"exact p_{q}" for q in q_ids)
            q_proof = (
                f"(by intro e h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; "
                f"rcases h with {rc}; {exs})"
            )

        if len(chunks) == 1:
            m_proof = (
                f"(by intro p h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; "
                f"rw [h]; exact p_{i}_s0)"
            )
        else:
            rc = " | ".join(["rfl"] * len(chunks))
            exs = "; ".join(f"exact p_{i}_s{ci}" for ci in range(len(chunks)))
            m_proof = (
                f"(by intro p h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; "
                f"rcases h with {rc}; {exs})"
            )

        out_parts.append(
            f"set_option maxRecDepth 32000 in\n"
            f"theorem p_{i} : Imp {mz_hex} {L} :=\n"
            f"  imp_of_chk (Q := {q_str}) (M := {m_str}) (by decide) (by decide) (by decide)\n"
            f"    {q_proof}\n"
            f"    (by decide)\n"
            f"    {m_proof}\n\n"
        )

    last_idx = n_nodes - 1
    if int(nodes[last_idx][0], 16) == 0xfffffffff:
        out_parts.append(f"theorem p_full : Imp 0xfffffffff {k} := p_{last_idx}\n\n")
    else:
        out_parts.append(
            f"theorem p_full : Imp 0xfffffffff {k} :=\n"
            f"  imp_inherit (by decide) (by decide) (by decide) p_{last_idx}\n\n"
        )

    gate_lines = ",\n    ".join(
        f"⟨GateOp.{op}, [{a}, {b}]⟩" for op, a, b in gates
    )
    out_parts.append(f"""theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ {k - 1} ∧
    PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => T.testBit (6 * u.val + v.val)) C) :=
  no_rep {k - 1} p_full

open PEqualNP.CircuitLowerBounds in
def witness : Circuit :=
  ⟨[{gate_lines}], {12 + k - 1}⟩

theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ {k} ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

end PEqualNP.Outside.{uid}

theorem PEqualNP.Outside.{uid} : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ {k} ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C →
  {k} ≤ C.size) :=
  ⟨PEqualNP.Outside.{uid}.upper,
    fun C h1 _ h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => PEqualNP.Outside.{uid}.no_smaller ⟨C, h1, h, h3⟩)⟩
""")

    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, f"{uid}.lean")
    content = "".join(out_parts)
    with open(path, "w") as f:
        f.write(content)
    print(f"OK {path} k={k}")


if __name__ == "__main__":
    main()
