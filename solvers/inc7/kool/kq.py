import os
import re,subprocess,time,sys
def run(rows,k,binp=os.path.join(os.path.dirname(os.path.abspath(__file__)),"ko"),tmo=600):
    p=subprocess.run(["/bin/sh","-c","ulimit -s 65520; exec "+binp],input=f"{k}\n"+" ".join(map(str,rows))+"\n",capture_output=True,text=True,timeout=tmo)
    out=p.stdout.splitlines(); hdr=out[0] if out else p.stderr[-300:]
    ks=[(int(l.split()[1]),l.split()[2]=="true",int(l.split()[3])) for l in out if l.startswith("K ")]
    return hdr,ks
if __name__=="__main__":
    for fn,k in [("koolkao-117983.lean",7),("koolkao-117982.lean",8)]:
        s=open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"ref",fn)).read()
        rows=[eval(re.search(r"^def n%d : ℕ := (.*)$"%v,s,re.M)[1].replace("^","**")) for v in range(7)]
        t=time.time(); hdr,ks=run(rows,k)
        print(fn,hdr,"kids",len(ks),"any true",any(r for _,r,_ in ks),"sum ms",sum(x for *_,x in ks)//1000,"max ms",max((x for *_,x in ks),default=0)//1000,f"wall {time.time()-t:.1f}s")
