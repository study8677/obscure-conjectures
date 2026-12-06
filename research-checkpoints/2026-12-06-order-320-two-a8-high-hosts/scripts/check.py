from fractions import Fraction as F
from itertools import product
from math import comb
def need(t0,mc,k,A,B):
    e=comb(A-1,2)+comb(B-1,2)
    return max(t0-k-2*e-mc*k,(t0-k)//2-e-comb(k,2))
def modes(c,K,hh,mc,mn,le,budget,t0):
    out=[]
    for k in range(0,K+1,2):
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
            if Z>=need(t0,mc,k,A,B) and loss<=budget-5*k:out.append((k,A,B))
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
for h,c,K,hh,mc,mn,le,bu,t0,nlo,extreme in [
    (50,52,36,38,32,25,28,188,1712,236,{26:8,27:1,28:2}),
    (58,60,46,46,40,33,36,232,2436,120,{34:8,35:1,36:2}),
]:
    raw=modes(c,K,hh,mc,mn,le,bu,t0)
    assert len(raw)==(56 if h==50 else 83)
    B0=min(extreme)
    assert mn==B0-1 and le==B0+2
    assert max(f for f in range(nlo+1) if feasible(f,F(f*B0,B0+1)-3,0))==6
    for B in extreme:
        assert all(3-r+F(r*r,B+1)<0 for r in range(4,B-2))
        for k,A,b in raw:
            if b==B:
                f=min(k,extreme[B])
                bound=f*min(mc,B-1+min(2,A-1))+(k-f)*(A+1)
                assert bound<need(t0,mc,k,A,B)
    out=[]
    for B in sorted({b for k,a,b in raw}):
        local=[(k,a)for k,a,b in raw if b==B]
        if B in extreme:continue
        if B<24:out += [(k,A,B)for k,A in local];continue
        opts=list(cap_options(B,le,nlo))
        for k,A in local[:]:
            u=max(sum(f*min(mc,B-i-1+min(A-1,2))for i,f in enumerate(fs))+(k-sum(fs))*(A+1)
                  for fs in opts if sum(fs)<=k)
            if u<need(t0,mc,k,A,B):local.remove((k,A))
        upper=max(sum(f*(B-i)*(B-i-3)for i,f in enumerate(fs)) for fs in opts)
        req=B*min((need(t0,mc,k,A,B)-k*(A+1)for k,A in local),default=10**9)
        print(h,B,upper,req if local else "no local mode")
        if local and upper>=req:out += [(k,A,B)for k,A in local]
    assert max(b for k,a,b in out)==(23 if h==50 else 29)
    if h==58:
        assert [(a,b)for k,a,b in out if a==7]==[(7,23)]
        assert F(7*23,7+23)>F(320,60)
        out=[row for row in out if row[1]!=7]
    print(h,'remaining modes:',len(out),'maxima:',max(a for k,a,b in out),max(b for k,a,b in out))
