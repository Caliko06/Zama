#!/usr/bin/env python3
"""child6lb.py <row.json> <out_dir>: LOWER-BOUND-ONLY child of the value6 parents (six-input HasCircuitSize).

Accepted statement (whitespace-insensitive):
  ∀ t : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (T : ℕ).testBit (tableIndex x)) t → L ≤ t
optionally wrapped as `(…)`. Engine = value6gen's LowU certificate (ra/lowu_gen + Markov-1/2 chain), witness half cut.
Monotone tables (no Markov chain) are SKIPped (exit 2): the two-certificate thm_mono needs a second LowU(false) run.
Prints `OK <path> k=0`; exit != 0 when no certificate is found (never fakes a proof).
"""
import json, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import value6gen as v  # noqa: E402  (module-level code is only function defs + T0)

ST = re.compile(r"^\(?∀ t : ℕ, (?:PEqualNP\.MetaComplexity\.)?HasCircuitSize 6 \(fun x : Fin 6 → Bool => \((\d+) : ℕ\)\.testBit "
                r"\((?:PEqualNP\.MetaComplexity\.)?tableIndex x\)\) t → (\d+) ≤ t\)?$")
TAIL = {
    2: """set_option maxHeartbeats 0 in
theorem lb_nm2 {tab V p0 p1 p2 p3 : Nat}
    (hp0 : p0 < 64) (hp1 : p1 < 64) (hp2 : p2 < 64) (hp3 : p3 < 64)
    (h01 : p0 &&& p1 = p0) (h12 : p1 &&& p2 = p1) (h23 : p2 &&& p3 = p2)
    (ht0 : tab.testBit p0 = true) (ht1 : tab.testBit p1 = false)
    (ht2 : tab.testBit p2 = true) (ht3 : tab.testBit p3 = false)
    (hnt : !trivW true full64 tab = true)
    (hLow : LowU true full64 tab (V - 2)) :
    ∀ t : Nat, HasCircuitSize 6 (fOf tab) t → V ≤ t := by
  rintro t ⟨C, hF, ht, hcmp⟩
  have hn2 := markov2_of_chain hF hcmp hp0 hp1 hp2 hp3 h01 h12 h23 ht0 ht1 ht2 ht3
  have hbin := lowU_to_circ_lb hLow hnt C hF (fun h => by cases h) hcmp
  have hsp := countP_split C.gates
  change C.gates.length ≤ t at ht
  omega

set_option maxHeartbeats 0 in
theorem main_thm : ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → %(V)d ≤ t :=
  lb_nm2 (p0 := %(p0)d) (p1 := %(p1)d) (p2 := %(p2)d) (p3 := %(p3)d)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) root_f
""",
    1: """set_option maxHeartbeats 0 in
theorem lb_nm1 {tab V p0 p1 : Nat}
    (hp0 : p0 < 64) (hp1 : p1 < 64) (h01 : p0 &&& p1 = p0)
    (ht0 : tab.testBit p0 = true) (ht1 : tab.testBit p1 = false)
    (hnt : !trivW true full64 tab = true)
    (hLow : LowU true full64 tab (V - 1)) :
    ∀ t : Nat, HasCircuitSize 6 (fOf tab) t → V ≤ t := by
  rintro t ⟨C, hF, ht, hcmp⟩
  have hn1 := markov1_of_pair hF hcmp hp0 hp1 h01 ht0 ht1
  have hbin := lowU_to_circ_lb hLow hnt C hF (fun h => by cases h) hcmp
  have hsp := countP_split C.gates
  change C.gates.length ≤ t at ht
  omega

set_option maxHeartbeats 0 in
theorem main_thm : ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → %(V)d ≤ t :=
  lb_nm1 (p0 := %(p0)d) (p1 := %(p1)d)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) root_f
""",
}


def lowu(T: int, L: int, ms: int):
    p = subprocess.run([str(v.LOWU_BIN), str(T), str(L), str(ms)], capture_output=True, text=True, timeout=ms / 1000 + 5)
    if p.returncode == 0 and p.stdout.strip():
        c = json.loads(p.stdout)
        return c if c.get("ok") else None
    return None


def emit(N: int, T: int, V: int, nlb: int, ch, cert, name: str = "") -> str:
    full = v.emit_lean(N, T, V, [], nlb, ch, cert)       # dummy witness, cut below
    a = full.index("def witG")
    head_end = full.index("\n", a) + 1                    # drop only the `def witG` line
    full = full[:a] + full[head_end:]
    m = full.index("theorem main_thm")
    m = full.rindex("set_option maxHeartbeats 0 in", 0, m)
    n = full.index("\nend PEqualNP.Outside.")
    pk = dict(V=V, p0=ch[0], p1=ch[1], p2=ch[2] if nlb == 2 else 0, p3=ch[3] if nlb == 2 else 0)
    mod = f"V_meta_{N}__k{V}"
    stmt = (f"theorem {name or 'PEqualNP.Outside.' + mod} : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => ({T} : ℕ).testBit "
            f"(PEqualNP.MetaComplexity.tableIndex x)) t → {V} ≤ t :=\n  PEqualNP.Outside.{mod}.main_thm\n")
    return full[:m] + TAIL[nlb] % pk + full[n:full.index("theorem PEqualNP.Outside.")] + stmt


def hexify(text: str) -> str:
    """Large decimal literals in `def <x> : List Nat := [..]` as hex: same kernel terms, ~15% fewer bytes (root trace is 240 KB)."""
    def conv(m):
        return m.group(1) + re.sub(r"\b\d{12,}\b", lambda d: hex(int(d.group(0))), m.group(2))
    return re.sub(r"^(def \w+ : List Nat := )(\[[^\n]*\])$", conv, text, flags=re.M)


def shortnames(text: str) -> str:
    """rf_f_<i> -> r<i>: the certificate-node identifiers repeat ~8x per node (-3 KB). The engine has no such names."""
    assert "rf_f_" in text and not re.search(r"\br\d+_", text.split("def rf_f_0_pts")[0])
    return re.sub(r"\brf_f_(\d+)", r"r\1", text)


def main() -> int:
    row, out = json.load(open(sys.argv[1])), Path(sys.argv[2])
    if "gaps" in row:
        mm = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next((g for g in row["gaps"] if mm and g["id"] == mm[1]), row["gaps"][0])
    m = ST.match(" ".join(row["statement"].split()))
    if not m:
        print("SKIP: not a six-input lower-bound statement", file=sys.stderr); return 2
    T, V = int(m[1]), int(m[2])
    nlb, ch = v.find_markov(T)
    if nlb == 0:
        print("SKIP: monotone-chain-free table (needs thm_mono)", file=sys.stderr); return 2
    cert = lowu(T, V - nlb, int(os.environ.get("V6_LOWU_MS", "2500")))
    if cert is None:
        print(f"FAIL no LowU certificate for L={V - nlb} (k>={V}) T={T}", file=sys.stderr); return 3
    N = int(re.search(r"(\d+)$", row["id"])[1])
    text = shortnames(hexify(emit(N, T, V, nlb, ch, cert, row.get("module") or "")))
    if len(text.encode()) >= 524288:
        print("FAIL file >= 512 KiB", file=sys.stderr); return 3
    out.mkdir(parents=True, exist_ok=True)
    # one top-level namespace + imports exactly row["imports"]
    body = text.split("\n", 1)[1]
    text = "\n".join("import " + i for i in row["imports"]) + "\n" + body
    path = out / os.path.basename(row.get("file") or f"V_meta_{N}__k{V}.lean")
    path.write_text(text, encoding="utf-8")
    print(f"OK {path.resolve()} k=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
