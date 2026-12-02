import sys,re,time,json; import w7
def f(T,x): return (T>>x)&1
def recipe(T,mode):
    mint=[x for x in range(128) if f(T,x) and all(not f(T,x&~(1<<v)) for v in range(7) if (x>>v)&1)]
    maxf=[x for x in range(128) if not f(T,x) and all(f(T,x|(1<<v)) for v in range(7) if not (x>>v)&1)]
    hd1=[(x,x&~(1<<v)) for x in range(128) if f(T,x) for v in range(7) if (x>>v)&1 and not f(T,x&~(1<<v))]
    E=set()
    if "m" in mode: E|={(x,y) for x in mint for y in maxf}
    if "h" in mode: E|=set(hd1)
    if "b" in mode: E|={(x,x&~(1<<v)) for x in mint for v in range(7) if (x>>v)&1}|{(y|(1<<v),y) for y in maxf for v in range(7) if not (y>>v)&1}
    cnt={}
    for x,y in E: cnt[x]=cnt.get(x,0)+1; cnt[y]=cnt.get(y,0)+1
    S=sorted(range(128),key=lambda p:(-cnt.get(p,0),p))[:64]
    return S,sorted(E)
if __name__=='__main__':
    T=int(sys.argv[1]); target=int(sys.argv[2]); mode=sys.argv[3]
    S,E=recipe(T,mode); L=w7.encode7(T,S,E); print("mode",mode,"pairs",len(E),"NN",L["NN"],flush=True)
    t=time.time(); lem=w7.lemmas(L,J=int(sys.argv[4]) if len(sys.argv)>4 else 6)
    print("lemmas",len(lem),f"{time.time()-t:.0f}s",flush=True)
    for Lr in range(target-2,target+1):
        a=time.time(); r=w7.root(L,lem,Lr); print("root",Lr,r,f"{time.time()-a:.0f}s",flush=True)
        if not r: break
