#!/usr/bin/env python3
"""hullgen.py <row.json> <out_dir>: "Relation R on n classes: the 0/1 points of its hull modulo k are (not) exactly the
relation". Decides the claim over Z_k. True (hull = relation): a few affine functionals that vanish on the relation and
separate every other point. False: one outside point with its affine combination. A unit whose side is false prints SKIP.
Prints `OK <path> k=0`."""
import itertools, json, os, re, sys

HEAD = re.compile(r"∑ i : Fin (\d+), if p i = true then 2 \^ \(i : Nat\) else 0 : Nat\) ∈ \(\{([\d, ]*)\} : Finset Nat\)"
                  r" ↔ \((\d+) : Nat\) = 1\)\)")


def span(gens, k, dim):
    """Z_k-span of gens, each element with its coefficients over gens."""
    seen = {(0,) * dim: {}}
    for j, g in enumerate(gens):
        if g in seen:
            continue
        for v, c in list(seen.items()):
            for m in range(1, k):
                w = tuple((a + m * b) % k for a, b in zip(v, g))
                if w not in seen:
                    seen[w] = {**c, j: m}
    return seen


def main():
    row, out = json.load(open(sys.argv[1])), sys.argv[2]
    if "gaps" in row:
        uid = re.search(r"(L-\w+-\d+)", os.path.basename(sys.argv[1]))
        row = next(g for g in row["gaps"] if uid is None or g["id"] == uid[1])
    st = row["statement"].strip()
    m = HEAD.search(st)
    mod = re.search(r"(?:hull (\d+) rel = rel|(rel) = hull (\d+) rel)\)?$", st)
    neg = st.startswith("¬")
    rel_src = re.search(r"let rel : Finset \(Fin \d+ → Bool\) :=\s*\n(.*?)(?=\nlet bit :|\nrel = hull )", st, re.S)
    if not (m and mod and rel_src):
        sys.exit("SKIP: another shape")
    n, flag, k = int(m[1]), int(m[3]), int(mod[1] or mod[3])
    swapped = bool(mod[2])
    members = {int(v) for v in m[2].split(",") if v.strip()}
    if not (1 <= n <= 8 and 2 <= k <= 5):
        sys.exit("SKIP: size out of range")
    points = [tuple(bool(i >> j & 1) for j in range(n)) for i in range(2 ** n)]
    rel = [i for i in range(2 ** n) if (i in members) == (flag == 1)]
    gens = [(1,) + tuple(int(b) for b in points[i]) for i in rel]
    hull = span(gens, k, n + 1)
    extra = [i for i in range(2 ** n) if i not in rel and (1,) + tuple(int(b) for b in points[i]) in hull]
    if bool(extra) != neg:
        sys.exit(f"SKIP: this side is false (points outside the relation in its hull: {len(extra)})")
    uid = row["id"].replace("-", "_")
    ns = f"PEqualNP.Outside.{uid}"
    vec = lambda xs: "![" + ", ".join(xs) + "]"
    L = [f"""import Mathlib
import PEqualNP.Defs

namespace {ns}

open Finset

def bit (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

def rel : Finset (Fin {n} → Bool) :=
{rel_src[1]}

def Hull (x : Fin {n} → Bool) : Prop :=
  ∃ c : (Fin {n} → Bool) → ZMod {k},
    (∑ p ∈ rel, c p) = 1 ∧ ∀ i, (∑ p ∈ rel, c p * bit {k} (p i)) = bit {k} (x i)
"""]
    if not neg:
        todo = {i for i in range(2 ** n) if i not in rel}
        ann = [f for f in itertools.product(range(k), repeat=n + 1)
               if all(sum(a * b for a, b in zip(f, g)) % k == 0 for g in gens)]
        cover = {f: {i for i in todo if (f[0] + sum(f[j + 1] for j in range(n) if points[i][j])) % k} for f in ann}
        certs = []
        while todo:
            f = max(ann, key=lambda f: len(cover[f] & todo))
            assert cover[f] & todo, "no separating functional"
            certs.append(f)
            todo -= cover[f]
        body = ",\n  ".join(f"({f[0]}, {vec([str(a) for a in f[1:]])})" for f in certs)
        L.append(f"""def val (f : ZMod {k} × (Fin {n} → ZMod {k})) (p : Fin {n} → Bool) : ZMod {k} :=
  f.1 + ∑ i, f.2 i * bit {k} (p i)

def certs : List (ZMod {k} × (Fin {n} → ZMod {k})) := [
  {body}]

theorem certs_zero : ∀ f ∈ certs, ∀ p ∈ rel, val f p = 0 := by decide +kernel

theorem certs_sep : ∀ x : Fin {n} → Bool, x ∉ rel → ∃ f ∈ certs, val f x ≠ 0 := by decide +kernel

theorem val_hull (x : Fin {n} → Bool) (c : (Fin {n} → Bool) → ZMod {k}) (h1 : (∑ p ∈ rel, c p) = 1)
    (h2 : ∀ i, (∑ p ∈ rel, c p * bit {k} (p i)) = bit {k} (x i))
    (f : ZMod {k} × (Fin {n} → ZMod {k})) (hf : ∀ p ∈ rel, val f p = 0) : val f x = 0 := by
  have e : (∑ p ∈ rel, c p * val f p) = val f x := by
    unfold val
    have comb : ∀ s : Finset (Fin {n} → Bool), (∑ p ∈ s, c p * (f.1 + ∑ i, f.2 i * bit {k} (p i)))
        = (∑ p ∈ s, c p) * f.1 + ∑ i, f.2 i * ∑ p ∈ s, c p * bit {k} (p i) := by
      intro s   -- over an abstract set: on a concrete small `rel`, rfl closes goals early and the script breaks
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun p _ => by ring))
    calc (∑ p ∈ rel, c p * (f.1 + ∑ i, f.2 i * bit {k} (p i)))
        = (∑ p ∈ rel, c p) * f.1 + ∑ i, f.2 i * ∑ p ∈ rel, c p * bit {k} (p i) := comb rel
      _ = f.1 + ∑ i, f.2 i * bit {k} (x i) := by simp only [h1, h2, one_mul]
  rw [← e]
  exact Finset.sum_eq_zero (fun p hp => by rw [hf p hp, mul_zero])

theorem hull_iff (x : Fin {n} → Bool) : Hull x ↔ x ∈ rel := by
  constructor
  · rintro ⟨c, h1, h2⟩
    by_contra hx
    obtain ⟨f, hf, ne⟩ := certs_sep x hx
    exact ne (val_hull x c h1 h2 f (certs_zero f hf))
  · intro hx
    refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
    · simp [Finset.sum_ite_eq', hx]
    · simp [ite_mul, Finset.sum_ite_eq', hx]
""")
        intro = "intro bit InHull hull rel\n  symm" if swapped else "intro rel bit InHull hull"
        proof = f"""  {intro}
  apply Finset.ext
  intro x
  show x ∈ @Finset.filter (Fin {n} → Bool) (fun x => {ns}.Hull x)
      (fun x => Classical.propDecidable ({ns}.Hull x)) Finset.univ ↔ x ∈ {ns}.rel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact {ns}.hull_iff x
"""
    else:
        x = extra[0]
        c = hull[(1,) + tuple(int(b) for b in points[x])]
        table = [0] * (2 ** n)
        for j, v in c.items():
            table[rel[j]] = v
        vecpt = vec(["true" if b else "false" for b in points[x]])
        L.append(f"""def coef (p : Fin {n} → Bool) : ZMod {k} :=
  ([{", ".join(map(str, table))}] : List (ZMod {k})).getD (∑ i : Fin {n}, if p i = true then 2 ^ (i : Nat) else 0) 0

def pt : Fin {n} → Bool := {vecpt}

theorem out_hull : Hull pt := ⟨coef, by decide +kernel, by decide +kernel⟩

theorem out_not : pt ∉ rel := by decide +kernel
""")
        proof = f"""  intro h
  have e : @Finset.filter (Fin {n} → Bool) (fun x => {ns}.Hull x)
      (fun x => Classical.propDecidable ({ns}.Hull x)) Finset.univ = {ns}.rel := {"h.symm" if swapped else "h"}
  have hm : {ns}.pt ∈ @Finset.filter (Fin {n} → Bool) (fun x => {ns}.Hull x)
      (fun x => Classical.propDecidable ({ns}.Hull x)) Finset.univ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact {ns}.out_hull
  rw [e] at hm
  exact {ns}.out_not hm
"""
    stmt = "\n".join("    " + line for line in st.split("\n"))
    L.append(f"""end {ns}

theorem {ns} : (
{stmt}) := by
{proof}""")
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, uid + ".lean")
    open(path, "w").write("\n".join(L))
    print(f"OK {path} k=0")


main()
