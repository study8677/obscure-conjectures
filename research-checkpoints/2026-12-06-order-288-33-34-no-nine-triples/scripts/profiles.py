from fractions import Fraction as F
from itertools import product,combinations
from math import isqrt
from functools import lru_cache

C,N=36,180
def square(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator
def sqrt(x):
    assert square(x)
    return F(isqrt(x.numerator),isqrt(x.denominator))
@lru_cache(None)
def options(u,v):
    B=u+v
    if u==1:
        return sorted((F(j)-F(j*j,B),F(j,B),-j)for j in range(v+1)if F(j)-F(j*j,B)<=3)
    return sorted({(F(K)-F(s*s,B),F(v*a+u*b,B),s)
        for K in range(4)for a in range(min(u,K)+1)for b in range(-(K-a),K-a+1,2)
        if (a!=0 or b==K) and (a!=u or b==-(K-a)) and (s:=a-b) is not None and F(K)-F(s*s,B)<=3})
def profiles(components):
    r=73-sum(u+v-1 for u,v,H in components)
    Q=C*288-C*C*sum(F(u*v,u+v)for u,v,H in components)
    means=[(C*F(u*v,u+v)-H)/N for u,v,H in components]
    assert Q>0
    P=[]
    if r>0:
        for t in product(*(options(u,v)for u,v,H in components)):
            eta=3-sum(x[0]for x in t);p=C*(1-sum(x[1]for x in t));G=eta-p*p/Q
            if G>=0 and (r>1 or G==0): P.append((t,p,G))
    return r,Q,means,P
def classes(P):
    S={}
    for (t,p,G) in P:
        assert G>0
        ref=next((r for r in S if square(G/r)),G)
        S.setdefault(ref,[]).append((t,p,G))
    return S
def within(rows,target):
    return all(min(row[i]for row in rows)<=x<=max(row[i]for row in rows)for i,x in enumerate(target))
def cliques(g):
    def R(C,P,X):
        if not P and not X:
            yield tuple(C);return
        u=max(P|X,key=lambda u:len(P&g[u]))
        for v in sorted(P-g[u]):
            yield from R(C+[v],P&g[v],X&g[v])
            P.remove(v);X.add(v)
    return R([],set(range(len(g))),set())
def consistent(rows,b):
    M=[list(r)+[x]for r,x in zip(zip(*rows),b)];p=0
    for j in range(len(rows)):
        u=next((i for i in range(p,len(M))if M[i][j]),None)
        if u is None:continue
        M[p],M[u]=M[u],M[p];v=M[p][j];M[p]=[x/v for x in M[p]]
        for i in range(p+1,len(M)):
            if M[i][j]:
                v=M[i][j];M[i]=[x-v*y for x,y in zip(M[i],M[p])]
        p+=1
    return not any(not any(row[:-1]) and row[-1] for row in M)
