#!/usr/bin/env python3
"""Generate a kernel-checked Table 2 proof from one desk row."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

AUTO = Path(__file__).resolve().parent
DIAG_CHECKER = Path(__file__).resolve().with_name("v4_gen_diag")
sys.dont_write_bytecode = True
sys.path.insert(0, str(AUTO))
from gen_dir3 import MAX_LEAN_BYTES, STMT, _emit_v4_lean, _v4_probe_lb, evaluate, prune


INPUTS = [sum(1 << x for x in range(64) if x >> i & 1) for i in range(6)]


def reuse_equal_wires(raw):
    values = INPUTS.copy()
    wire = list(range(6))
    gates = []
    for op, a, b in raw:
        a, b = wire[a], wire[b]
        value = values[a] & values[b] if op == "and" else values[a] | values[b]
        if value not in values:
            values.append(value)
            gates.append((op, a, b))
        wire.append(values.index(value))
    last = wire[-1]
    return prune(gates[:last - len(INPUTS) + 1]) if last >= len(INPUTS) else []


def find_witness(hi, lo, bound):
    binary = AUTO / "sa6_dec"

    def attempt(size, seed, seconds):
        result = subprocess.run(
            [str(binary), str(hi), str(lo), str(size), str(seconds), str(seed)],
            capture_output=True, text=True, timeout=seconds + 2,
        )
        if result.returncode != 0:
            return []
        matches = re.findall(r"(and|or)\((\d+),(\d+)\)", result.stdout)
        gates = [(op, int(a), int(b)) for op, a, b in matches]
        return reuse_equal_wires(gates) if gates else []

    batches = (
        ((bound, 1, 1.2), (bound + 1, 1, 1.2)),
        ((bound + 1, 2, 1.5), (bound + 2, 1, 1.5)),
        ((bound + 2, 2, 1.5), (bound + 3, 1, 1.5)),
        ((bound + 1, 3, 1.3), (bound + 3, 2, 1.3)),
    )
    with ThreadPoolExecutor(max_workers=2) as pool:
        for batch in batches:
            candidates = [pool.submit(attempt, *args) for args in batch]
            viable = [gates for task in candidates if 3 <= len(gates := task.result()) <= bound + 1]
            if viable:
                return min(viable, key=len)
    import time as _t   # stage 2 (clanker 19:33: sa6_dec is heavy-tailed; 6 seeds x 20s found 7/10 misses, median ~5.7s)
    procs = [subprocess.Popen([str(binary), str(hi), str(lo), str(bound + 1), "20", str(100 + i)],
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True) for i in range(6)]
    try:
        end = _t.time() + 22
        while _t.time() < end and any(p.poll() is None for p in procs):
            for p in procs:
                if p.poll() is not None and p.returncode == 0:
                    gates = reuse_equal_wires([(o, int(a), int(b)) for o, a, b in re.findall(r"(and|or)\((\d+),(\d+)\)", p.stdout.read())])
                    if 3 <= len(gates) <= bound + 1:
                        return gates
                    p.returncode = -1
            _t.sleep(0.1)
    finally:
        for p in procs:
            if p.poll() is None: p.kill()
    raise ValueError(f"no monotone witness within {bound + 1} gates")


def join_check_blocks(proof):
    helper = """theorem certRange {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := fun _ hl hh => treeBlockF_at h hl hh

"""

    def join(names):
        if len(names) == 1:
            return f"(certRange {names[0]})"
        mid = len(names) // 2
        return f"(block_join {join(names[:mid])} {join(names[mid:])})"

    def blocks(match):
        i, end = match["i"], int(match["end"])
        lower = 0
        check = f"check_{i}"
        names, decls = [], [f"abbrev {check} := {match['expr']}"]
        while lower < end:
            upper = min(lower + 128, end)
            name = f"nb_{i}_{len(names)}"
            names.append(name)
            decls.append(f"set_option maxHeartbeats 0 in\ntheorem {name} : treeBlockF {lower} {upper} {check} = true := by decide +kernel")
            lower = upper
        decls.append(f"theorem nc_{i} : ∀ j, 0 ≤ j → j < {end} → {check} j = true := {join(names)}")
        return "\n".join(decls)
    start = proof.index("def g_0 : Nat")
    pattern = (
        r"^set_option maxHeartbeats 0 in\ntheorem nb_(?P<i>\d+)_0 : treeBlockF 0 32 "
        r"\((?P<expr>[^\n]+)\) = true := by decide \+kernel\n"
        r".*?^theorem nc_(?P=i) : ∀ i, 0 ≤ i → i < (?P<end>\d+) → .*? i = true := nj_[\d_]+$"
    )
    return proof[:start] + helper + re.sub(pattern, blocks, proof[start:], flags=re.M | re.S)


def compact_certificate(cert, module, hi, lo, gates, statement):
    # Odd cursor codes select previously certified bounds. Try those
    # bounds in the checker so only even memo references need storage.
    data = json.loads(cert.read_text())
    for sub in data["subs"]:
        sub["curs"] = [
            [(token, code) for token, code in cursor if code % 2 == 0]
            for cursor in sub["curs"]
        ]
    cert.write_text(json.dumps(data))
    proof = _emit_v4_lean(cert, module, hi, lo, gates, statement)
    start = proof.index("def closeFallbackV4 ")
    end = proof.index("def stepLeafV4 ", start)
    fallback = proof[start:end].replace(
        "(Bool.rec true false (dagPartF",
        "(Bool.rec true (knownClosesF bounds st) (dagPartF",
    ).replace(
        "  rw [hsp, hkt, hdp]",
        "  rw [hsp, hkt, hdp, knownClosesF_eq hgoals st, knownCloses_sound hknown hsub nd hk hlive]",
    )
    proof = proof[:start] + fallback + proof[end:]
    return join_check_blocks(proof)


def prune_explicit_bounds(cert):
    # The diagnostic checker emits every bound closure as an odd cursor code.
    # Keep the root and its transitive bound dependencies, preserving their order.
    data = json.loads(cert.read_text())
    subs = data["subs"]
    reachable = set()

    def mark(index):
        if index in reachable:
            return
        reachable.add(index)
        sub = subs[index]
        for cursor in sub["curs"]:
            for _, code in cursor:
                if code % 2:
                    mark(sub["bds"][code // 2])

    mark(len(subs) - 1)
    indices = sorted(reachable)
    new_index = {old: new for new, old in enumerate(indices)}
    for old in indices:
        sub = subs[old]
        bds = sub["bds"]
        slots = sorted({code // 2 for cur in sub["curs"] for _, code in cur if code % 2})
        new_slot = {old: new for new, old in enumerate(slots)}
        sub["bds"] = [new_index[bds[slot]] for slot in slots]
        sub["curs"] = [
            [(token, 2 * new_slot[code // 2] + 1 if code % 2 else code) for token, code in cursor]
            for cursor in sub["curs"]
        ]
        sub["idx"] = new_index[old]
    data["subs"] = [subs[i] for i in indices]
    cert.write_text(json.dumps(data))


def emit_explicit_bounds(cert, module, hi, lo, gates, statement):
    prune_explicit_bounds(cert)
    proof = _emit_v4_lean(cert, module, hi, lo, gates, statement)
    if not proof:
        return proof
    # Explicit cursor entries already check bounds in stepLeafV4 and stepRootV4.
    start = proof.index('def closeFallbackV4 ')
    end = proof.index('def stepLeafV4 ', start)
    fallback = proof[start:end]
    implicit_bounds = (
        "    (Bool.rec\n"
        "      (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))\n"
        "      true (knownClosesTopF bounds st))"
    )
    if implicit_bounds not in fallback:
        return None
    fallback = fallback.replace(
        implicit_bounds,
        "    (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))",
    )
    bound_lemma = fallback.index("  have hkt :")
    partition_lemma = fallback.index("  have hdp :", bound_lemma)
    fallback = fallback[:bound_lemma] + fallback[partition_lemma:]
    fallback = fallback.replace("rw [hsp, hkt, hdp]", "rw [hsp, hdp]")
    return proof[:start] + fallback + proof[end:]


def generate_certificate(checker, hi, lo, size, cert):
    cert.unlink(missing_ok=True)
    result = subprocess.run(
        [str(checker), str(hi), str(lo), str(size - 1), "--json", str(cert)],
        capture_output=True, text=True, timeout=30,
    )
    return result.returncode == 0 and cert.exists()


def generate(row_path, output):
    row = json.loads(row_path.read_text())
    gaps = row["gaps"]
    if len(gaps) != 1:
        gaps = [gap for gap in gaps if Path(gap["file"]).name == output.name]
    (gap,) = gaps
    match_module = re.fullmatch(r"PEqualNP\.Outside\.(L_meta_\d+)", gap["module"])
    if not match_module:
        raise ValueError("expected a Table 2 module")
    module = match_module[1]
    statement = gap["statement"]
    match = re.search(r"Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)", statement)
    if not match or statement != STMT.format(hi=match[1], lo=match[2]):
        raise ValueError("expected the positive Table 2 statement")
    hi, lo = map(int, match.groups())
    table = (hi << 32) | lo

    checker = str(AUTO / "v4_gen")
    bound = _v4_probe_lb(checker, hi, lo)
    if bound < 3:
        raise ValueError("no usable certified binary-gate bound")
    gates = find_witness(hi, lo, bound)
    if not all(evaluate(gates, x) == (table >> x) & 1 for x in range(64)):
        raise ValueError("monotone witness does not match the truth table")

    with TemporaryDirectory(prefix="table2-") as tmp:
        cert = Path(tmp) / "cert.json"
        proof = None
        if DIAG_CHECKER.exists():
            try:
                if generate_certificate(DIAG_CHECKER, hi, lo, len(gates), cert):
                    proof = emit_explicit_bounds(cert, module, hi, lo, gates, statement)
            except subprocess.TimeoutExpired:
                pass
        if not proof or len(proof.encode()) > MAX_LEAN_BYTES:
            if not generate_certificate(checker, hi, lo, len(gates), cert):
                raise ValueError("binary-gate certificate generation failed")
            proof = _emit_v4_lean(cert, module, hi, lo, gates, statement)
            if proof and len(proof.encode()) > MAX_LEAN_BYTES:
                proof = compact_certificate(cert, module, hi, lo, gates, statement)
    if not proof:
        raise ValueError("missing Lean proof")
    if len(proof.encode()) > MAX_LEAN_BYTES:
        raise ValueError("proof exceeds the Lean source size limit")
    output.write_text(proof)
    return len(gates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("row", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    output = args.out.resolve()
    try:
        size = generate(args.row, output)
    except (KeyError, OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")
    print(f"OK {output} k={size}")


if __name__ == "__main__":
    main()
