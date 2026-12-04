#!/usr/bin/env python3
"""refutec6gen.py <row.json> <out_dir>:
Refute / lower-bound solver for 6-input HasCircuitSize waves (e.g. twin flip of ff3125fd8c ~110 units + child6lb):
  1) ¬ PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (T : ℕ).testBit (tableIndex x)) N
     (and parenthesized / unfolded ¬ ∃ C, FanInTwo C ∧ C.size ≤ N ∧ ...)  -> proves V = N + 1 lower bound.
  2) ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (...) t → V ≤ t     -> proves V lower bound.

Dual engine (both work identically on Mac Mini M4 + MacBook Air M5):
  - Fast path (0.03s): ra/lowu_gen + Markov-1/2 chain (via child6lb.emit).
  - Exact path (0.15-0.8s): ra/v6front ExactFront chunked-BFS certifier (max_layer=2048, max_total=4500),
    handling k=12..15 AND monotone tables where lowu_gen misses (verified on L-meta-139288).
Never fakes a proof.
"""
from __future__ import annotations
import json, os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import value6gen as v  # noqa: E402
import child6lb as c6  # noqa: E402

RE_LB = re.compile(
    r"^\(?∀ t : (?:ℕ|Nat), (?:PEqualNP\.MetaComplexity\.)?HasCircuitSize 6 "
    r"\(fun x : Fin 6 → Bool => \((\d+) : (?:ℕ|Nat)\)\.testBit \((?:PEqualNP\.MetaComplexity\.)?tableIndex x\)\) t → (\d+) ≤ t\)?$"
)
RE_REF_HCS = re.compile(
    r"^¬\s*\(?(?:PEqualNP\.MetaComplexity\.)?HasCircuitSize 6 "
    r"\(fun x : Fin 6 → Bool => \((\d+) : (?:ℕ|Nat)\)\.testBit \((?:PEqualNP\.MetaComplexity\.)?tableIndex x\)\) (\d+)\)?$"
)
RE_REF_EX = re.compile(
    r"^¬\s*\(?∃ C : (?:PEqualNP\.CircuitLowerBounds\.)?Circuit,\s*"
    r"(?:PEqualNP\.MetaComplexity\.)?FanInTwo C ∧ C\.size ≤ (\d+) ∧ "
    r"∀ x : Fin 6 → Bool, C\.eval \(List\.ofFn x\) = "
    r"(?:\(fun x : Fin 6 → Bool => )?\((\d+) : (?:ℕ|Nat)\)\.testBit \((?:PEqualNP\.MetaComplexity\.)?tableIndex x\)(?:\) x)?\)?$"
)


def parse_stmt(st: str):
    flat = " ".join(st.strip().split())
    m = RE_LB.match(flat)
    if m:
        return "lb", int(m.group(1)), int(m.group(2)), None
    m = RE_REF_HCS.match(flat)
    if m:
        T, N = int(m.group(1)), int(m.group(2))
        return "refute", T, N + 1, N
    m = RE_REF_EX.match(flat)
    if m:
        N, T = int(m.group(1)), int(m.group(2))
        return "refute", T, N + 1, N
    return None


def try_lowu(uid_num: int, T: int, V: int, mod: str, st: str, imports: list[str], mode: str, N_ub: int | None) -> str | None:
    nlb, ch = v.find_markov(T)
    if nlb == 0 or not v.LOWU_BIN.is_file():
        return None
    ms = int(os.environ.get("V6_LOWU_MS", "2500"))
    cert = c6.lowu(T, V - nlb, ms)
    if cert is None:
        return None
    aux_mod = f"V_meta_{uid_num}__k{V}"
    raw = c6.shortnames(c6.hexify(c6.emit(uid_num, T, V, nlb, ch, cert, "__PLACEHOLDER_THM__")))
    idx = raw.index("theorem __PLACEHOLDER_THM__")
    prefix = raw[:idx].split("\n", 1)[1]
    imp_hdr = "\n".join("import " + i for i in (imports or ["PEqualNP.Defs"])) + "\n"
    if mode == "lb":
        tail = f"theorem {mod} : {st} :=\n  PEqualNP.Outside.{aux_mod}.main_thm\n"
    else:
        tail = (
            f"theorem {mod} : {st} :=\n"
            f"  fun h => Nat.not_le_of_gt (by decide : {N_ub} < {V}) (PEqualNP.Outside.{aux_mod}.main_thm {N_ub} h)\n"
        )
    full = imp_hdr + prefix + tail
    return full if len(full.encode("utf-8")) < 524288 else None


def try_v6front(uid_num: int, T: int, V: int, mod: str, st: str, imports: list[str], mode: str, N_ub: int | None) -> str | None:
    if not (v.V6F_BIN.is_file() and v.V6F_TMPL.is_file()):
        return None
    max_lay = int(os.environ.get("REF6_MAX_LAYER", "2048"))
    max_tot = int(os.environ.get("REF6_MAX_STATES", "4500"))
    ns = f"{mod}_aux"
    with tempfile.TemporaryDirectory(prefix="ref6_") as td:
        out_tmp = os.path.join(td, "v6f.lean")
        em = subprocess.run(
            [
                str(v.V6F_BIN), "--emit", str(T), str(V), ns, "__DUMMY_THM__",
                "⟨[], 0⟩", str(v.V6F_TMPL), out_tmp, str(max_lay), str(max_tot),
            ],
            capture_output=True, text=True, timeout=25,
        )
        if em.returncode != 0 or not os.path.isfile(out_tmp):
            return None
        raw = open(out_tmp, encoding="utf-8").read()

    # Cut witness upper-bound section and extract exact lower-bound proof script
    w_marker = f"def witness{V} : Circuit :="
    r_marker = f"  refine ⟨upper{V}, ?_⟩\n"
    if w_marker not in raw or r_marker not in raw:
        return None
    before_wit = raw[:raw.index(w_marker)]
    lb_tactics = raw[raw.index(r_marker) + len(r_marker):]

    # Replace initial `import PEqualNP.Defs` with row's exact imports
    lines = before_wit.splitlines()
    body_start = next((i for i, ln in enumerate(lines) if ln.startswith("namespace ")), 1)
    imp_hdr = "\n".join("import " + i for i in (imports or ["PEqualNP.Defs"]))

    lb_decl = (
        f"theorem lb_thm : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 "
        f"(fun x : Fin 6 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → {V} ≤ s := by\n"
        f"{lb_tactics.rstrip()}\n\n"
        f"end {ns}\n\n"
    )
    if mode == "lb":
        final_thm = f"theorem {mod} : {st} :=\n  {ns}.lb_thm\n"
    else:
        final_thm = (
            f"theorem {mod} : {st} :=\n"
            f"  fun h => Nat.not_le_of_gt (by decide : {N_ub} < {V}) ({ns}.lb_thm {N_ub} h)\n"
        )
    # Strip any -- line comments (public PRs carry proof code only)
    body_lines = [ln for ln in lines[body_start:] if not ln.lstrip().startswith("--")]
    full = imp_hdr + "\n\n" + "\n".join(body_lines) + "\n" + lb_decl + final_thm
    return full if len(full.encode("utf-8")) < 524288 else None


def main() -> int:
    raw = json.load(open(sys.argv[1]))
    row = (raw.get("gaps") or [None])[0] or raw.get("gap") or raw
    out_dir = Path(sys.argv[2])
    st = row["statement"].strip()
    parsed = parse_stmt(st)
    if not parsed:
        print("SKIP: statement not 6-input HasCircuitSize refute/lb", file=sys.stderr)
        return 2
    mode, T, V, N_ub = parsed
    uid = row.get("id", "L-meta-0")
    uid_num = int(re.search(r"(\d+)$", uid).group(1))
    mod = row.get("module") or f"PEqualNP.Outside.L_meta_{uid_num}"
    imports = row.get("imports") or ["PEqualNP.Defs"]

    lean = try_lowu(uid_num, T, V, mod, st, imports, mode, N_ub)
    if lean is None:
        lean = try_v6front(uid_num, T, V, mod, st, imports, mode, N_ub)
    if lean is None:
        print(f"FAIL no LB>={V} certificate for T={T}", file=sys.stderr)
        return 3

    out_dir.mkdir(parents=True, exist_ok=True)
    fname = os.path.basename(row.get("file") or f"L_meta_{uid_num}.lean")
    path = out_dir / fname
    path.write_text(lean, encoding="utf-8")
    print(f"OK {path.resolve()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
