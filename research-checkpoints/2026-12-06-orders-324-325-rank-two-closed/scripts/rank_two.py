from math import isqrt
from re import fullmatch
from itertools import product
from fractions import Fraction
from collections import Counter

def pair(n,b,c,di,dj,A,B):
    t=b*c; cap=isqrt(A*B)
    return tuple(p for p in range(-cap+(cap-t)%n,cap+1,n)
        if any(max(0,di+dj-2*z-n+2)<= (p+t)//n-(b+c-di-dj)*z <=min(di,dj)-z for z in (0,1)))

def model(n,l,h,a,b,c,r,s,t,H):
    assert r==2
    ds=(l,h);counts=(n-H,H);diag=tuple(n*(d*d+(1-b-c)*d+b*c)-b*c for d in ds)
    D=n*(a-b)*(a-c)
    if min(diag)<0 or sum(k*v for k,v in zip(counts,diag))!=2*D:return
    if diag[1]<=0:return
    I,J=(0,1) if diag[0] else (1,1)
    A,B=diag[I],diag[J]
    allowed=[[pair(n,b,c,d,e,diag[i],diag[j]) for j,e in enumerate(ds)] for i,d in enumerate(ds)]
    for P in allowed[I][J]:
        d=A*B-P*P
        if d<=0:continue
        anchors=((I,A,P),(J,P,B))
        types=[]
        for j,N in enumerate(diag):
            for x,y in product(allowed[I][j],allowed[J][j]):
                if B*x*x-2*P*x*y+A*y*y==N*d:types.append((j,x,y))
        types=sorted(set(types)|set(anchors))
        def pairing(p,q):
            j,x,y=p;k,z,w=q
            v=B*x*z-P*(x*w+y*z)+A*y*w
            if v%d:return False
            return v//d in allowed[j][k]
        S=[p for p in types if all(p==q or pairing(p,q) for q in anchors)]
        # Every type outside S necessarily absent in this basis. A
        # type without possible diagonal pairing has multiplicity at most one.
        caps=[counts[p[0]] if pairing(p,p) else 1 for p in S]
        E=[[int(p[0]==i) for p in S] for i in (0,1)]
        e=list(counts)
        for k in (1,2):E.append([p[k] for p in S]);e.append(0)
        for k,j,v in ((1,1,A),(1,2,P),(2,2,B)):
            E.append([p[k]*p[j] for p in S]);e.append(D*v)
        lo=[int(p in anchors) for p in S]
        yield P,S,E,e,lo,caps,pairing

def rows(path):
    for row in open(path):
        if not row.rstrip().endswith(': retain'):continue
        m=fullmatch(r'survivor (\d+) (\d+) (\d+) integer \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+) : retain',row.strip())
        if m is not None:
            t=tuple(map(int,m.groups()))
            if t[6]==2:yield t

