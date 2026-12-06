from fractions import Fraction as F
from itertools import product
from math import comb
def need(t0,mc,k,A,B):
    e=comb(A-1,2)+comb(B-1,2)
    return max(t0-k-2*e-mc*k,(t0-k)//2-e-comb(k,2))
def modes(c,K,hh,mc,mn,le,budget,t0):
    out=[]
    for k in range(t0%2,K+1,2):
        for A in range(1,hh+3):
            B=c-k-A
            if not A<=B<=hh+2:continue
            U,V=A-1,B-1
            pool={}
            for r,s in product(range(U+1),range(V+1)):
                if r+s>mc or (r<U and r>=mn) or (s<V and s>=mn):continue
                w=r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))
                if w>3:continue
                p=(A>le and r==U,B>le and s==V)
                pool[p]=max(pool.get(p,0),r+s)
            z=-1
            for i,j,t in product(range(2),repeat=3):
                if i+j+t>k or i+t>1 or j+t>1:continue
                v={(0,0):k-i-j-t,(1,0):i,(0,1):j,(1,1):t}
                if all(not n or p in pool for p,n in v.items()):
                    z=max(z,sum(n*pool[p] for p,n in v.items() if n))
            if z<0:continue
            Z=min(z,U*min(k,hh+2-A)+V*min(k,hh+2-B))
            loss=U*max(0,hh+2-A-k)+V*max(0,hh+2-B-k)
            if Z>=need(t0,mc,k,A,B) and loss<=budget-3*k:out.append((k,A,B))
    return out
def feasible(n,d,mu):
    return not n or d<=F(3,2) or d*(d-3)<=mu*(n-1)
def cap_options(B,le,nlows):
    ln=le-2
    fmax=max(f for f in range(nlows+1) if feasible(f,F(B*f,B+1)-3,ln-B))
    rmax=max(f for f in range(nlows+1) if feasible(f,F((B-3)*f,B+1)-2,ln-B+2))
    assert (2*B-7)-9>B+1 and B-8-9>0
    assert (B-2)**2>9*(2*B+3) and (B-5)**2>9*(B+5)
    for f0,f1,f2 in product(range(fmax+1),range(rmax+1),range(B//2+1)):
        if f2>=2 and f0+f1+f2>le+6-B:continue
        u=f0+f1
        if u:
            s=F((B*u-f1)**2,B*(B+1))
            if not feasible(u,s/u-3,ln-B+2):continue
            if f2 and s>3*u+f0*(le-B+2)+f1*(le-B+3):continue
        yield f0,f1,f2

def upper(k,A,B,mc,fs):
    U=k*(A+1)
    for i,f in enumerate(fs):
        covering=min(k,f); k-=covering
        u=min(mc,B-i-1+min(2,A-1))
        assert u>=A+1
        U+=covering*(u-(A+1))
    return U

def branch_fit(t0,mc,B,local,fs):
    excess=sum(f*(B-i)*(B-i-3) for i,f in enumerate(fs))
    choices={}
    for d in range(min(2,fs[1])+1):
        for e in range(1+int(fs[2]>0)):
            possible=[need(t0,mc,k,A,B)-k*(A+1) for k,A in local
                      if upper(k,A,B,mc,(fs[0],fs[1]-d,fs[2]-e))>=need(t0,mc,k,A,B)]
            if possible:choices[d,e]=min(possible)
    if not choices or B*min(choices.values())>excess:return False
    states={(0,0):0}
    for j in range(B):
        nxt={}
        for (s,t),cost in states.items():
            for (d,e),v in choices.items():
                x,y=s+d,t+e
                if x<=fs[1] and y<=2*fs[2] and cost+v<nxt.get((x,y),10**9):
                    nxt[x,y]=cost+v
        states=nxt
    return states.get((fs[1],2*fs[2]),10**9)<=excess

for c,K,hh,mc,mn,le,bud,t0,nlo,maxB,want in [
    (48,36,38,34,31,32,112,1636,260,31,29),
    (60,47,50,46,43,44,145,2755,212,41,38),
]:
    raw=modes(c,K,hh,mc,mn,le,bud,t0)
    assert len(raw)==(52 if c==48 else 64)
    survivors=[]
    # Starting maximum for c=48 already uses its earlier local table.
    for B in sorted({b for k,a,b in raw if 24<=b<=maxB}):
        local=[(k,A)for k,A,b in raw if b==B]
        rr=[fs for fs in cap_options(B,le,nlo) if branch_fit(t0,mc,B,local,fs)]
        if rr:survivors.append(B)
        print(c,B,len(rr))
    assert max(survivors)==want
    print('maximum large host',c,want)
