"""Willakone direct 7-input Sol variant: encoder + native oracle (compiled once per unit, queries over stdin)."""
import re, os, subprocess, hashlib
HERE=os.path.dirname(os.path.abspath(__file__)); W7=os.path.join(HERE,"orc","w7"); os.makedirs(W7,exist_ok=True); NV=7
import shutil as _shutil
def _find_leanc():
    c = _shutil.which("leanc")
    if c: return c
    try:
        pref = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        cand = os.path.join(pref, "bin", "leanc")
        if os.path.isfile(cand): return cand
    except Exception:
        pass
    return os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanc")
LEANC = _find_leanc()
def inZ(p,Z): return all(not((Z>>v)&1 and (p>>v)&1) and not((Z>>(v+NV))&1 and not (p>>v)&1) for v in range(NV))
def encode7(T,S,E):
    assert len(S)==64
    E=sorted(set(E)); rows={}; cols={}
    for x,y in E: rows.setdefault(x,[]).append(y); cols.setdefault(y,[]).append(x)
    pos=[(p,0) for p in S]; A=[0]*64; segsX=[]; segsY=[]
    for x in sorted(rows):
        s1=len(pos)-1
        for y in sorted(rows[x]): pos.append((x,y)); A.append(1)
        pos.append((0,0)); A.append(0); segsX.append((s1,len(pos)-1))
    for y in sorted(cols):
        s1=len(pos)-1
        for x in sorted(cols[y]): pos.append((x,y)); A.append(1)
        pos.append((0,0)); A.append(0); segsY.append((s1,len(pos)-1))
    NN=len(pos); AA=sum(1<<k for k in range(NN) if A[k]); rawP=[]
    for v in range(NV):
        w=0
        for k,(lo,hi) in enumerate(pos):
            if k<64: w|=((lo>>v)&1)<<k
            elif A[k]: w|=((lo>>v)&1)<<k | ((hi>>v)&1)<<(k+NN)
        rawP.append(w)
    TG=AA|sum(((T>>S[k])&1)<<k for k in range(64))
    HX=sum(1<<b for a,b in segsX); HY=sum(1<<b for a,b in segsY)
    L=dict(T=T,S=list(S),E=E,pos=pos,NN=NN,AA=AA,rawP=rawP,TG=TG,HX=HX,HY=HY,segsX=segsX,segsY=segsY)
    L["cut"]=[kill(L,1<<i) for i in range(2*NV)]; return L
def kill(L,Z):
    m=0
    for k,(lo,hi) in enumerate(L["pos"]):
        if not (L["AA"]>>k)&1:
            if not inZ(lo,Z): m|=1<<k     # plain points and separators (point 0), as willakone
        elif (L["AA"]>>k)&1 and not(inZ(lo,Z) and inZ(hi,Z)): m|=1<<k
    return m
H=hex
def lst(xs): return "["+", ".join(xs)+"]"
def data_lines(L):
    return [f"def NN : Nat := {L['NN']}", f"def AA : Nat := {H(L['AA'])}", f"def HX : Nat := {H(L['HX'])}", f"def HY : Nat := {H(L['HY'])}",
      "def segsX : List (ℕ × ℕ) := "+lst(f"({a}, {b})" for a,b in L["segsX"]),
      "def segsY : List (ℕ × ℕ) := "+lst(f"({a}, {b})" for a,b in L["segsY"]),
      "def rawP : List ℕ := "+lst(H(w) for w in L["rawP"]), f"def TG : ℕ := {H(L['TG'])}",
      "def cutMasks : List ℕ := "+lst(H(w) for w in L["cut"]), "def exclusions : List ℕ := []"]
DATA=r"(bigNat_\d+|NN|AA|HX|HY|segsX|segsY|rawP|TG|cutMasks|exclusions|row\d+g\d+|rt\d|rt|tm|main)"
def core():
    s=open(os.path.join(HERE,"orc","WR.lean")).read()
    s=s[:s.index("\ndef tm ")]+"\n"
    s=re.sub(r"^def "+DATA+r"\b[^\n]*\n((?:  [^\n]*\n)*)","",s,flags=re.M)
    return s
MAIN='''
def parseQ : List Nat → List (ℕ × ℕ)
  | a :: b :: r => (a, b) :: parseQ r
  | _ => []
partial def loop (i : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let l ← i.getLine
  if l.isEmpty then return
  let ws := (((l.replace "\n" "").splitOn " ").filter (· ≠ "")).map String.toNat!
  let r : Bool := match ws with
    | 0 :: z :: L :: q => okE [] (parseQ q) (z, L)
    | 1 :: K :: t :: q => chk [] (parseQ q) 0 K t FF 1
    | 2 :: q => pOk 0 (parseQ q)
    | 3 :: K :: t :: H :: ph :: q => chk [] (parseQ q) 0 K t H ph
    | _ => false
  o.putStrLn s!"{r}"; o.flush
  loop i o
def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
'''
def build(L):
    src=core()
    i=src.index("structure W where")
    src=src[:i]+"\n".join(data_lines(L))+"\n"+src[i:]+MAIN
    h=hashlib.sha1(src.encode()).hexdigest()[:12]; b=os.path.join(W7,"o_"+h)
    if not os.path.exists(b):
        open(b+".lean","w").write(src)
        env=os.environ.copy()
        if "ELAN_TOOLCHAIN" not in env:
            tc=os.path.expanduser(os.environ.get("PNP_REPO","~/pnp-work2"))+"/lean/lean-toolchain"
            if os.path.isfile(tc):
                env["ELAN_TOOLCHAIN"]=open(tc).read().strip()
        p=subprocess.run(["lean",b+".lean","-c",b+".c"],cwd=os.path.join(HERE,"orc"),env=env,capture_output=True,text=True)
        if p.returncode: raise RuntimeError(p.stdout[-2000:]+p.stderr[-2000:])
        p=subprocess.run([LEANC,b+".c","-O2","-o",b],env=env,capture_output=True,text=True)
        if p.returncode: raise RuntimeError(p.stderr[-2000:])
    return b
class Oracle:
    def __init__(s,L): s.b=build(L); s.p=subprocess.Popen(["/bin/sh","-c","ulimit -s 65520; exec "+s.b],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    def q(s,*ws):
        s.p.stdin.write(" ".join(map(str,ws))+"\n"); s.p.stdin.flush(); return s.p.stdout.readline().strip()=="true"
    def okE(s,Q,Z,L): return s.q(0,Z,L,*[x for e in Q for x in e])
    def chk(s,Q,K,t): return s.q(1,K,t,*[x for e in Q for x in e])
    def pOk(s,Q): return s.q(2,*[x for e in Q for x in e])
    def close(s): s.p.stdin.close(); s.p.wait()
def pr(T,Z): return [e for e in T if (Z & e[0])==Z and Z!=e[0]]

import select, itertools, threading
from concurrent.futures import ThreadPoolExecutor
class TOracle(Oracle):
    """Oracle with a per-query timeout: a stuck search counts as 'not proved' and the process restarts."""
    def __init__(s,L,tmo=20): s.L=L; s.tmo=tmo; Oracle.__init__(s,L)
    def q(s,*ws):
        s.p.stdin.write(" ".join(map(str,ws))+"\n"); s.p.stdin.flush()
        r,_,_=select.select([s.p.stdout],[],[],s.tmo)
        if not r:
            s.p.kill(); s.p.wait(); Oracle.__init__(s,s.L); return None
        return s.p.stdout.readline().strip()=="true"
def subcubes7(d):
    for vs in itertools.combinations(range(NV),d):
        for vals in itertools.product((0,1),repeat=d):
            yield sum(1<<(v if b==0 else v+NV) for v,b in zip(vs,vals))
def nonconst(L,Z):
    pts=[p for p in L["S"] if inZ(p,Z)]+[p for e in L["E"] for p in e if inZ(p,Z)]
    return len({(L["T"]>>p)&1 for p in pts})==2
def lemmas(L,J=6,levels=(3,2,1),Lmax=15,tmo=20,log=print):
    pool=[TOracle(L,tmo) for _ in range(J)]; lk=threading.Lock(); free=list(pool); known=[]
    def best(Z,base):
        with lk: O=free.pop()
        try:
            Q=pr(base,Z); lo=max([e[1] for e in Q],default=0); got=None
            for Lv in range(max(lo+1,2),Lmax+1):
                r=O.okE(Q,Z,Lv)
                if not r: break
                got=Lv
            return (Z,got)
        finally:
            with lk: free.append(O)
    with ThreadPoolExecutor(J) as ex:
        for d in levels:
            base=list(known); Zs=[Z for Z in subcubes7(d) if nonconst(L,Z)]
            t=time.time(); res=[r for r in ex.map(lambda Z: best(Z,base),Zs) if r[1]]
            known+=res; log(f"  level d={d}: {len(Zs)} Z, {len(res)} lemmas, L hist {sorted({l for _,l in res})} {time.time()-t:.0f}s")
    for O in pool: O.close()
    return known
def root(L,lem,Lr,tmo=120):
    O=TOracle(L,tmo); rt=[e for e in lem if e[1]>=6]
    ok=O.pOk(rt)
    for t in range(Lr):
        if not ok: break
        r=O.chk(rt,Lr-1,t); ok = (r is False)
    O.close(); return ok
import time
def prune(L,lem,Lr,minL=6,J=6):
    """Keep only lemmas with L>=minL; re-verify every kept lemma against the reduced lower levels and the root."""
    d=lambda Z: bin(Z).count("1")
    keep=[e for e in lem if e[1]>=minL]
    O=TOracle(L,60); ok=True
    for lev in (3,2,1):
        base=[e for e in keep if d(e[0])>lev]
        for e in [e for e in keep if d(e[0])==lev]:
            if not O.okE(pr(base,e[0]),*e): ok=False; break
        if not ok: break
    O.close()
    return keep if ok and root(L,keep,Lr) else None

MMv=71
def pieces(L,rt,K,t,heavy=0.05,nsingle=20):
    """None if the full (FF,1) piece is cheap; else willakone-style split: one bulk H, single-bit heavy H's, and (0,1)."""
    O=TOracle(L,300); fl=[x for e in rt for x in e]
    a=time.time(); r=O.q(1,K,t,*fl); tf=time.time()-a
    assert r is False, (t,r)
    if tf<heavy: O.close(); return None
    tm=[]
    for b in range(MMv):
        a=time.time(); r=O.q(3,K,t,1<<b,0,*fl); tm.append((time.time()-a,b)); assert r is False
    singles=[b for _,b in sorted(tm,reverse=True)[:nsingle]]
    bulk=sum(1<<b for b in range(MMv) if b not in singles)
    assert O.q(3,K,t,bulk,0,*fl) is False and O.q(3,K,t,0,1,*fl) is False
    O.close(); return [(bulk,0)]+[(1<<b,0) for b in sorted(singles)]+[(0,1)]
