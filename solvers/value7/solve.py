"""ROW.json OUTDIR [--gates JSON] -> V_meta_<N>__k<k>.lean via willakone direct 7-input variant. Prints 'OK path k=K'."""
import sys,os,re,json,time,subprocess
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import w7, emit7
from w7try import recipe
t0=time.time()
def log(m): print(f"[gen7 {time.time()-t0:6.1f}s] {m}",file=sys.stderr,flush=True)
row=json.load(open(sys.argv[1])); out=os.path.abspath(sys.argv[2]); os.makedirs(out, exist_ok=True)
if "gaps" in row:
    uid=re.search(r"(L-meta-\d+)",os.path.basename(sys.argv[1]))[1]; row=next(g for g in row["gaps"] if g["id"]==uid)
N=int(re.search(r"(\d+)$",row["id"])[1]); T=int(re.search(r"table (\d+)",row["title"])[1])
ubp=None
if "--gates" in sys.argv: ub=json.loads(sys.argv[sys.argv.index("--gates")+1])
else: ubp=subprocess.Popen([sys.executable,os.path.join(HERE,"ub7.py"),str(T),"--time",os.environ.get("UB_T","8")],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True)
S,E=recipe(T,os.environ.get("W7_MODE","h")); L=w7.encode7(T,S,E)
lem=w7.lemmas(L,J=int(os.environ.get("W7_J","4")),log=lambda m:log(m))
if ubp: ub=json.loads(ubp.communicate()[0].strip().splitlines()[-1])
k=ub["k"]; gates=ub["gates"]; log(f"ub k={k}")
lb=k if k and w7.root(L,lem,k,tmo=90) else None   # only lb==k matters: one root call at k, no 10..16 sweep (its failing top step burned up to 90 s)
if lb is None and ubp:   # an 8 s CGP may stop above the optimum: search 50 s more, then retry the root at the new k
    ub2=json.loads(subprocess.run([sys.executable,os.path.join(HERE,"ub7.py"),str(T),"--time","50"],capture_output=True,text=True).stdout.strip().splitlines()[-1])
    if ub2["k"]<k: ub=ub2; k=ub["k"]; gates=ub["gates"]; log(f"ub2 k={k}"); lb=k if w7.root(L,lem,k,tmo=90) else None
log(f"N={N} lower bound at k: {lb}")
if k and lb is not None and lb<k:   # gap: richer pairs (hd1 + minterm/maxfalse + their neighbours) closed 114270 (13 -> 14)
    S,E=recipe(T,"hbm"); L=w7.encode7(T,S,E); lem=w7.lemmas(L,J=int(os.environ.get("W7_J","4")),log=lambda m:log(m))
    if w7.root(L,lem,k,tmo=120): lb=k
    log(f"retry hbm lb={lb}")
if not k or lb!=k: log(f"FAIL lb={lb} ub={k}"); sys.exit(3)
log(f"root {k} proved, {len(lem)} lemmas")
for mL in (6,5,4):
    pl=w7.prune(L,lem,k,mL)
    if pl is not None: lem=pl; log(f"pruned to {len(lem)} lemmas (L>={mL})"); break
d=lambda Z: bin(Z).count("1")
rt=[e for e in lem if e[1]>=6]; split={}
for t in range(k):
    P=w7.pieces(L,rt,k-1,t)
    if P: split[t]=P
log(f"split t={sorted(split)}")
path=emit7.assemble(N,k,T,L,[e for e in lem if d(e[0])==3],[e for e in lem if d(e[0])==2],[e for e in lem if d(e[0])==1],gates,os.path.join(out,f"V_meta_{N}__k{k}.lean"),split)
log("emitted"); print(f"OK {path} k={k}")
