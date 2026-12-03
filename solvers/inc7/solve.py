"""ROW.json OUTDIR -> L_meta_<N>.lean for 'Increasing seven-input ... AND/OR one no larger' (koolkao template). Prints 'OK path k=0'."""
import sys,os,re,json,time,subprocess
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(HERE,"kool"))
from kq import run
TPL=os.path.join(HERE,"ref","koolkao-117983.lean"); t0=time.time()
def log(m): print(f"[kgen {time.time()-t0:6.1f}s] {m}",file=sys.stderr,flush=True)
row=json.load(open(sys.argv[1])); out=sys.argv[2]
if "gaps" in row:
    uid=re.search(r"(L-meta-\d+)",os.path.basename(sys.argv[1]))[1]; row=next(g for g in row["gaps"] if g["id"]==uid)
N=int(re.search(r"(\d+)$",row["id"])[1]); T=int(re.search(r"table (\d+)",row["title"])[1])
f=lambda x:(T>>x)&1
assert all(f(x|(1<<v))>=f(x) for x in range(128) for v in range(7)), "not monotone"
# gate elimination first (no search, ~0.2 s; k-sandhu PR 118945): falls through when its bound is short of m-1
if os.path.exists(os.path.join(HERE,"gegen.py")):
    g=subprocess.run([sys.executable,os.path.join(HERE,"gegen.py"),sys.argv[1],out],capture_output=True,text=True,env={**os.environ,"GE_T":os.environ.get("GE_T","3")})
    log(f"gegen rc={g.returncode} {(g.stdout+g.stderr).strip().splitlines()[-1:] }")
    if g.returncode==0 and g.stdout.startswith("OK "): print(g.stdout.strip()); sys.exit(0)
p=subprocess.run([sys.executable,os.path.join(HERE,"ub7.py"),str(T),"--time",os.environ.get("UB_T","20")],capture_output=True,text=True)
ub=json.loads(p.stdout.strip().splitlines()[-1]); gates=ub["gates"]; m=ub["k"]
if not m or any(g[0]=="not" for g in gates): log(f"FAIL ub {ub}"); sys.exit(4)
K=m-3; log(f"N={N} monotone ub m={m} -> search K={K}")
def pairs(extra):
    hd1=[(x,x&~(1<<v)) for x in range(128) if f(x) for v in range(7) if (x>>v)&1 and not f(x&~(1<<v))]
    hd2=[(x,x&~((1<<a)|(1<<b))) for x in range(128) if f(x) for a in range(7) for b in range(a+1,7) if (x>>a)&1 and (x>>b)&1 and not f(x&~((1<<a)|(1<<b)))]
    mint={x for x in range(128) if f(x) and all(not f(x&~(1<<v)) for v in range(7) if (x>>v)&1)}
    maxf={y for y in range(128) if not f(y) and all(f(y|(1<<v)) for v in range(7) if not (y>>v)&1)}
    key=lambda e:(-(e[0] in mint)-(e[1] in maxf),e)
    P=sorted(hd1,key=key)
    rest=sorted([e for e in hd2 if e[0] in mint or e[1] in maxf],key=key)+sorted([e for e in hd2 if not(e[0] in mint or e[1] in maxf)],key=key)
    P=(P+rest[extra:]+rest[:extra])[:128]
    while len(P)<128: P.append(P[len(P)%max(1,len(P))])
    return P
def rows_of(P):
    R=[]
    for v in range(7):
        w=0
        for i,(x,y) in enumerate(P): w|=((x>>v)&1)<<i | ((y>>v)&1)<<(128+i)
        R.append(w)
    return R
best=None
for extra in (0,16,32):
    P=pairs(extra); R=rows_of(P)
    if len(set(R))<7 or len(set(P))<128: log(f"skip extra={extra}: dup pairs/rows"); continue
    hdr,ks=run(R,K,tmo=int(os.environ.get("K_TMO","900")))
    ok=hdr.startswith("onlyfull true goal false cut true") and ks and not any(r for _,r,_ in ks)
    log(f"extra={extra} {hdr} kids={len(ks)} sum={sum(x for *_,x in ks)//1000}ms ok={ok}")
    if ok: best=(R,ks); break
if not best: log("FAIL search"); sys.exit(3)
R,ks=best
# chunk kids by native time (kernel ~ proportional): budget per chunk
B=int(os.environ.get("K_CHUNK_US","2000000")); chunks=[]; cur=[]; acc=0
for i,_,us in ks:
    if cur and acc+us>B: chunks.append(cur); cur=[]; acc=0
    cur.append(i); acc+=us
chunks.append(cur)
s=open(TPL).read()
s=s.replace("L_meta_114562",f"L_meta_{N}")
s=re.sub(r"^def bigNat_0 : Nat := .*$",lambda _:f"def bigNat_0 : Nat := {hex(T)}",s,count=1,flags=re.M)
s=s.replace("311926108172265746519693496443195146368",str(T))
def h64(w): return [(w>>(64*j))&(2**64-1) for j in (3,2,1,0)]
for v in range(7):
    a,b,c,d=h64(R[v])
    s=re.sub(r"^def r%d : W := .*$"%v,lambda _:f"def r{v} : W := ({hex(a)}#64 ++ {hex(b)}#64 ++ {hex(c)}#64 ++ {hex(d)}#64 : BitVec 256)",s,count=1,flags=re.M)
    s=re.sub(r"^def n%d : ℕ := .*$"%v,lambda _:f"def n{v} : ℕ := ((({hex(a)} * 2 ^ 64 + {hex(b)}) * 2 ^ 64 + {hex(c)}) * 2 ^ 64 + {hex(d)})",s,count=1,flags=re.M)
i=s.index("def F (x : Fin 7 → Bool)"); head,tail=s[:i],s[i:]
tail=tail.replace("searchN 0 7 ",f"searchN 0 {K} ").replace("8 < binaryCost",f"{K+1} < binaryCost").replace("run_of_build t 8 ",f"run_of_build t {K+1} ")
tail=tail.replace("searchN_complete 0 t.toNat ht' hD 7 ",f"searchN_complete 0 t.toNat ht' hD {K} ").replace("ws.length ≤ 7 + 2",f"ws.length ≤ {K} + 2")
e=K+2-7
tail=tail.replace("kidsRoot 2 rowsN",f"kidsRoot {e} rowsN").replace("root 0 7 2 rowsN",f"root 0 {K} {e} rowsN").replace("root_split 0 7 2 rowsN",f"root_split 0 {K} {e} rowsN")
tail=tail.replace("have e : 7 + 2 - rowsN.length = 2",f"have e : {K} + 2 - rowsN.length = {e}")
a=tail.index("set_option maxRecDepth 32000 in\nset_option maxHeartbeats 0 in\ntheorem qr_"); b=tail.index("theorem root_goal")
n=len(ks); SO="set_option maxRecDepth 32000 in\nset_option maxHeartbeats 0 in\n"
blk=SO+f"theorem qr_{n} : anyK (node 0 {K}) (List.drop {n} kR) = false := by\n  decide +kernel\n"
for c in reversed(chunks):
    st,ln=c[0],len(c)
    blk+=SO+f"theorem cr_{st} : anyK (node 0 {K}) (List.take {ln} (List.drop {st} kR)) = false := by\n  decide +kernel\n"
    blk+=f"theorem qr_{st} : anyK (node 0 {K}) (List.drop {st} kR) = false :=\n  chainK (node 0 {K}) kR {st} {ln} {st+ln} rfl cr_{st} qr_{st+ln}\n"
blk+=f"theorem pr : anyK (node 0 {K}) kR = false := startK _ _ qr_0\n\n"
tail=tail[:a]+blk+tail[b:]
G="PEqualNP.CircuitLowerBounds.GateOp"
wg=", ".join(f"⟨{G}.{op}, [{x}, {y}]⟩" for op,x,y in gates); o=7+len(gates)-1
tail=re.sub(r"^def wg : List PEqualNP.CircuitLowerBounds.Gate := .*$",lambda _:f"def wg : List PEqualNP.CircuitLowerBounds.Gate := [{wg}]",tail,count=1,flags=re.M)
tail=tail.replace("⟨wg, 16⟩",f"⟨wg, {o}⟩").replace("⟨PEqualNP.Outside.L_meta_%d.wg, 16⟩"%N,f"⟨PEqualNP.Outside.L_meta_{N}.wg, {o}⟩").replace(".size = 10 := rfl",f".size = {len(gates)} := rfl")
tail=tail.replace("rcases hg with "+" | ".join(["rfl"]*10)+" <;> simp","rcases hg with "+" | ".join(["rfl"]*len(gates))+" <;> simp")
path=os.path.join(out,f"L_meta_{N}.lean"); open(path,"w").write(head+tail)
log(f"emitted chunks={len(chunks)}"); print(f"OK {path} k=0")
