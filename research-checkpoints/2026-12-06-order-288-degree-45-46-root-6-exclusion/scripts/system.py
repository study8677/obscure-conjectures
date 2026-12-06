from itertools import combinations
from math import comb
from fractions import Fraction as F
from components import allowed,census,split

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cases():
    P=sorted({tuple(sorted(split(J,t))) for J,t in census(allowed())})
    C=sorted({c for p in P for c in p})
    assert len(P)==137 and len(C)==139
    return P,C

def patterns(J,L):
    u=len(J)
    small=[m for m,k in L for _ in range(k)]
    B=u+len(small)
    root=[(i,j) for j,m in enumerate(small) for i in range(u) if m>>i&1]
    assert sum(J)==len(root) and min(J)>=11 and B>=14
    adj=[sum(1<<ii for ii,(ii0,jj0) in enumerate(root) if ii!=p and (i==ii0 or j==jj0)) for p,(i,j) in enumerate(root)]
    z0=F(38*48,288)
    diag=lambda d:d*d+(1-38-48)*d+38*48-z0
    W=max(x for x in range(46) if (x-(45+46-38-48+z0))**2<=diag(45)*diag(46))
    V=max(x for x in range(46) if (x-z0)**2<=diag(45)*diag(46))
    E=int(diag(46)+2*46-38-48+z0); N=int(diag(46)+z0)
    cap=max(int(diag(45)+2*45-38-48+z0),int(diag(45)+z0))
    T0=(46**3+3*46**2-((6+38+48)*(46**2+46)-(6*38+6*48+38*48)*46+6*38*48*(1-F(1,288))))/2
    assert (W,E,N,cap,T0)==(31,36,30,28,757)
    arr=[[p for p,(i,j) in enumerate(root) if j==s] for s in range(len(small))]
    vals={}
    R=len(root)
    for q in range(1<<u):
        w=q.bit_count()
        elig=[j for j,m in enumerate(small) if q&m in (0,m)]
        for t in range(5-w):
            for ch in combinations(elig,t):
                s=w
                mask=sum(1<<l for l,(i,j) in enumerate(root) if q>>i&1)
                for j in ch:
                    if q&small[j]:
                        s+=1
                        for l in arr[j]:mask^=1<<l
                    else:
                        s-=1
                        for l in arr[j]:mask^=1<<l
                qB=(w+t)*B-s*s
                if not mask or 2*abs(s)>B or qB>3*B:continue
                if any((a&mask).bit_count()>(W if mask>>l&1 else V) for l,a in enumerate(adj)):continue
                if mask in vals:assert vals[mask]==qB
                vals[mask]=qB
    return small,root,adj,(W,V,E,N,cap,T0),B,vals

def system(J,L):
    small,root,adj,(W,V,E,N,cap,T0),B,vals=patterns(J,L)
    ms=sorted(vals); R=len(root)
    k=[46-a.bit_count() for a in adj]
    A=[[x>>i&1 for x in ms]for i in range(R)]; b=k[:]
    for p,(i,j) in enumerate(root):
        T_H=comb(J[i]-1,2)+comb(small[j].bit_count()-1,2)
        A.append([-(adj[p]&x).bit_count() if x>>p&1 else 0 for x in ms])
        b.append(int(-(2*(T0-T_H)-(1+W)*k[p])))
    unique=[(j,min(1 if x.bit_count()>cap else 240,(2*B)//(vals[x]-B) if vals[x]>B else 240))for j,x in enumerate(ms)]
    for j,t in unique:
        if t<240:
            A.append([int(j==i) for i in range(len(ms))]);b.append(t)
    for i,j in combinations(range(R),2):
        a=[int(x>>i&1 and x>>j&1)for x in ms]
        limit=(E if adj[i]>>j&1 else N)-(adj[i]&adj[j]).bit_count()
        if sum(t*bound for t,(_,bound) in zip(a,unique))>limit:
            A.append(a);b.append(limit)
    if (J,L)==((12,12),((3,12),)):
        dense=[int(x.bit_count()==20) for x in ms]
        assert sum(dense)==66 and all(vals[x]==40 for x in ms if x.bit_count()==20)
        A.append(dense);b.append(6)
    if (J,L)==((16,16,16),((3,8),(5,8),(6,8))):
        for i in range(3):
            rr=sum(1<<p for p,(h,j) in enumerate(root)if h==i)
            A.append([int(x.bit_count()==20 and (x&rr).bit_count()==16) for x in ms]);b.append(4)
            A.append([int(x.bit_count() in (30,32) and not (x&rr)) for x in ms]);b.append(1)
    A.append([1]*len(ms));b.append(240)
    return A,b,R,len(ms)
