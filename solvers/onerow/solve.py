"""ROW.json OUTDIR -> V_meta_<N>__k<k>.lean, 5x5 one-active-row-and-column value family. Prints 'OK path k=K'.
Minimum circuit from sol/ra/minc; certificate template from koolkao (pull 132980, Apache-2.0)."""
import sys,os,re,json,subprocess
HERE=os.path.dirname(os.path.abspath(__file__))
row=json.load(open(sys.argv[1])); out=sys.argv[2]
if "gaps" in row:
    uid=re.search(r"(L-meta-\d+)",os.path.basename(sys.argv[1]))[1]; row=next(g for g in row["gaps"] if g["id"]==uid)
N=int(re.search(r"(\d+)$",row["id"])[1]); T=int(re.search(r"table (\d+)",row["title"])[1])
assert row["title"].startswith("On one active row and one active column"), "other family"
MAXK=int(os.environ.get("ONE_MAXK","9"))
r=subprocess.run([os.path.join(HERE,"minc"),str(T),os.environ.get("MINC_T","20")],capture_output=True,text=True)
m=re.search(r"^k (\d+)\n((?:(?:and|or|not) -?\d+ -?\d+\n?)+)",r.stdout,re.M)
if not m: print("FAIL minc",r.stdout[-200:],file=sys.stderr); sys.exit(3)
k=int(m[1]); gates=[l.split() for l in m[2].split("\n") if l]
if k>MAXK or k<2: print(f"SKIP k={k} over {MAXK}"); sys.exit(0)
pts=[(a,b) for a in range(5) for b in range(5)]
on=[p for p in pts if T>>(5*p[0]+p[1])&1]; off=[p for p in pts if p not in on]
pairs=[(a,b) for a in on for b in off]
pairs.sort(key=lambda q:(q[0][0]!=q[1][0])+(q[0][1]!=q[1][1]))   # hardest pairs (differ in one coordinate) first
P=len(pairs); rows=[q[0] for q in pairs]+[q[1] for q in pairs]
inp=[sum(1<<j for j,(a,b) in enumerate(rows) if (a==i if i<5 else b==i-5)) for i in range(10)]
assert len(set(inp))==10 and all(x not in (0,(1<<2*P)-1) for x in inp)
def lit(x):
    limbs=[]
    while True:
        limbs.append(x&(2**64-1)); x>>=64
        if not x: break
    e=hex(limbs[-1])
    for l in reversed(limbs[:-1]): e=f"Nat.lor (Nat.shiftLeft ({e}) 64) {hex(l)}"
    return e
M=(1<<P)-1; M2=(1<<2*P)-1
big=[M,1<<P,M2,M2^M]+inp
bn="\n".join(f"def bigNat_{i} : Nat := {lit(v)}" for i,v in enumerate(big))
G="PEqualNP.CircuitLowerBounds.GateOp."
wit="⟨["+", ".join(f"⟨{G}{o}, [{a}{', '+b if o!='not' else ''}]⟩" for o,a,b in gates)+f"], {10+k-1}⟩"
# circuit evaluation check before emitting
vals=[sum(1<<p for p,(a,b) in enumerate(pts) if (a==i if i<5 else b==i-5)) for i in range(10)]
for o,a,b in gates: x=vals[int(a)]; vals.append((x&vals[int(b)]) if o=="and" else (x|vals[int(b)]) if o=="or" else (~x&(2**25-1)))
assert vals[-1]==T and len(gates)==k
s=open(os.path.join(HERE,"onerow_live.lean")).read()
N_C,W_C=16,64   # one kernel declaration per 64 roots (at most 1023), so the kernel frees its caches between pieces
opt="set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in\n"
ch="".join(f"{opt}lemma roots_ok_{i} : ((ROOTS.drop ({i} * {W_C})).take {W_C}).all (fun l => !nopt {k-1} l) = true := by decide +kernel\n" for i in range(N_C))
ch+=f"lemma hROOTS_len : ROOTS.length ≤ {N_C} * {W_C} := by\n  refine (List.length_filter_le _ _).trans ?_\n  rw [List.length_sublists]; decide +kernel\n"
ch+=f"lemma roots_ok : ROOTS.all (fun l => !nopt {k-1} l) = true := by\n  refine all_of_chunks ROOTS _ {W_C} {N_C} (by omega) (fun i hi => ?_) hROOTS_len\n  match i, hi with\n"
ch+="".join(f"  | {i}, _ => exact roots_ok_{i}\n" for i in range(N_C))+f"  | j + {N_C}, h => exact absurd h (by omega)"
uid=f"V_meta_{N}__k{k}"
for a,b in [("__BIGNATS__",bn),("__P__",str(P)),("__ROWS__","["+",".join(f"({a},{b})" for a,b in rows)+"]"),("__INP__","["+",".join(f"bigNat_{i}" for i in range(4,14))+"]"),
            ("__CHUNKS__",ch),("__T__",str(T)),("__K1__",str(k-1)),("__K__",str(k)),("__WIT__",wit),("__RFLS__"," | ".join(["rfl"]*k)),("__UID__",uid)]:
    s=s.replace(a,b)
path=os.path.join(out,uid+".lean"); open(path,"w").write(s); print(f"OK {path} k={k}")
