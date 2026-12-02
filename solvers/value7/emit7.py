"""Assemble a V_meta file on willakone's direct 7-input template (ref/willakone-117399.lean)."""
import re, os
HERE=os.path.dirname(os.path.abspath(__file__)); TPL=os.path.join(HERE,"ref","willakone-117399.lean")
import w7
SO="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
def dnf(T, lit, AND, OR):
    mint=[x for x in range(128) if (T>>x)&1 and all(not (T>>(x&~(1<<v)))&1 for v in range(7) if (x>>v)&1)]
    terms=[]
    for x in mint:
        vs=[v for v in range(7) if (x>>v)&1]; t=lit(vs[0])
        for v in vs[1:]: t=f"({t} {AND} {lit(v)})"
        terms.append(t)
    e=terms[0]
    for t in terms[1:]: e=f"({e} {OR} {t})"
    return e
def level_block(n, lem, gs, base):
    rows=[lem[i:i+gs] for i in range(0,len(lem),gs)] or [[]]
    d=[f"def row{n}g{j} : List (ℕ × ℕ) := ["+", ".join(f"({z}, {l})" for z,l in r)+"]" for j,r in enumerate(rows)]
    d.append(f"def rt{n} : List (ℕ × ℕ) := "+" ++ ".join(f"row{n}g{j}" for j in range(len(rows))))
    th=[SO+f"theorem row{n}g{j}ok : row{n}g{j}.all (fun e => okE [] (pr {base} e.1) e) = true := by decide +kernel" for j in range(len(rows))]
    th.append(f"theorem r{n} : rt{n}.all (fun e => okE [] (pr {base} e.1) e) = true := by\n  simp only [rt{n}, List.all_append, Bool.and_true, "+", ".join(f"row{n}g{j}ok" for j in range(len(rows)))+"]")
    return d, th
def assemble(N,k,T,L,lem3,lem2,lem1,gates,out,split=None):
    split=split or {}
    s=open(TPL).read()
    s=s.replace("V_meta_111994__k13",f"V_meta_{N}__k{k}")
    s=re.sub(r"^def bigNat_\d+ : Nat := [^\n]*\n","",s,flags=re.M)
    for l in w7.data_lines(L):
        nm=re.match(r"def (\w+)",l)[1]; s,c=re.subn(r"^def "+nm+r" : [^\n]*$",lambda m:l,s,count=1,flags=re.M); assert c==1,nm
    d3,t3=level_block(3,lem3,4,"[]"); d2,t2=level_block(2,lem2,4,"rt3"); d1,t1=level_block(1,lem1,1,"(rt2 ++ rt3)")
    a=s.index("def row3g0 "); b=s.index("def pr (T"); s=s[:a]+"\n".join(d3+d2+d1)+"\n"+s[b:]
    a=s.index(SO+"theorem row3g0ok"); b=s.index("lemma ir ")
    mid=("\n".join(t3)+"\nlemma i3 : ∀ e ∈ rt3, Imp [] e.1 e.2 := okAll (T := []) r3 (by simp)\n"+"\n".join(t2)+
         "\nlemma i2 : ∀ e ∈ rt2, Imp [] e.1 e.2 := okAll r2 i3\n"+"\n".join(t1)+"\nlemma i1 : ∀ e ∈ rt1, Imp [] e.1 e.2 := okAll r1 (apI i2 i3)\n")
    s=s[:a]+mid+s[b:]
    K=k-1
    a=s.index(SO+"theorem k12t0c0"); b=s.index("open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit")
    ks=""
    for t in range(k):
        P=split.get(t)
        if not P:
            ks+=(SO+f"theorem k{K}t{t}ok : chk [] rt 0 {K} {t} FF 1 = false := by decide +kernel\n"
               f"lemma k{K}t{t} : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 {K} {t} p.1 p.2 = false := one k{K}t{t}ok\n"); continue
        ml="["+", ".join(f"(({hex(h)}), {ph})" for h,ph in P)+"]"
        for j,(h,ph) in enumerate(P): ks+=SO+f"theorem k{K}t{t}c{j} : chk [] rt 0 {K} {t} ({hex(h)}) {ph} = false := by decide +kernel\n"
        ks+=SO+f"theorem k{K}t{t}full : mFull {ml} = true := by decide +kernel\n"
        ks+=(f"lemma k{K}t{t} : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 {K} {t} p.1 p.2 = false := by\n"
             f"  refine ⟨{ml}, k{K}t{t}full, fun p hp => ?_⟩\n  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp\n"
             "  rcases hp with "+" | ".join(["h"]*len(P))+"\n"+"\n".join(f"  · subst h; exact k{K}t{t}c{j}" for j in range(len(P)))+"\n")
    ks+=f"lemma iroot : Imp [] 0 {k} := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  interval_cases t\n"+"\n".join(f"  · exact k{K}t{t}" for t in range(k))+")\n"
    old=s[a:b]; tail=old[old.index("lemma iroot"):]; tail=tail[tail.index(")\n",tail.index("interval_cases"))+2:] if False else ""
    s=s[:a]+ks+"\n"+s[b:]
    s=re.sub(r"^def f \(x : Fin 7 → Bool\) : Bool := [^\n]*$",lambda m:"def f (x : Fin 7 → Bool) : Bool := "+dnf(T,lambda v:f"x {v}","&&","||"),s,count=1,flags=re.M)
    s=re.sub(r"^def EF : ℕ := [^\n]*$",lambda m:"def EF : ℕ := "+dnf(T,lambda v:f"rawP.getD {v} 0","&&&","|||"),s,count=1,flags=re.M)
    s=s.replace("340282366920938363131529263538367365120",str(T))
    g=", ".join(f"⟨.{op}, [{a}, {b}]⟩" if op!="not" else f"⟨.not, [{a}]⟩" for op,a,b,*_ in [tuple(x)+(0,) for x in gates])
    s=re.sub(r"^  ⟨\[⟨\.(and|or|not)[^\n]*\], \d+⟩$",lambda m:f"  ⟨[{g}], {7+len(gates)-1}⟩",s,count=1,flags=re.M)
    sec=s.index("section nin"); t=s[sec:]
    t=t.replace(": 13 ≤ t",f": {k} ≤ t").replace("have hge : 13 ≤",f"have hge : {k} ≤").replace("HasCircuitSize 7 target 13",f"HasCircuitSize 7 target {k}").replace("→ 13 ≤ t",f"→ {k} ≤ t")
    t=re.sub(r"\)\) 13 ∧\n",f")) {k} ∧\n",t)
    s=s[:sec]+t
    open(out,"w").write(s); return out
