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
cases=[
 ('14 plus two 15s, connected even',[(1,15,15),(1,15,15),(5,39,78)]),
 ('14 plus two 15s, disconnected even',[(1,15,15),(1,15,15),(2,16,32),(3,23,46)]),
 ('13 and 15, connected even',[(1,13,13),(1,15,15),(5,40,80)]),
 ('13 and 15, disconnected even',[(1,13,13),(1,15,15),(2,16,32),(3,24,48)]),
 ('Four 15s, eight triples and connected odd',[(4,44,60),(3,24,48)]),
 ('Four 15s, eight triples and disconnected odd',[(1,15,15),(3,29,45),(3,24,48)]),
 ('Four 15s, nine triples and connected odd',[(4,42,60),(3,24,48)]),
]
for label,T in cases:
    r,Q,means,P=profiles(T)
    print(label,': residual dimension',r,'; sum norm',Q,'; profiles',len(P))
    if r<2:
        assert not P
        continue
    assert r==2
    S=classes(P)
    keep={k:v for k,v in S.items()if within([[z[1] for z in t] for t,p,G in v],means)}
    rejected_leaf=total=0
    for ref,v in keep.items():
        V=[(t,p,e*sqrt(G/ref))for t,p,G in v for e in (1,-1)]
        g=[set()for _ in V]
        for i,j in combinations(range(len(V)),2):
            a,p,s=V[i];b,q,t=V[j]
            value=p*q/Q+s*t*ref-sum(F(x[2]*y[2],u+v)for x,y,(u,v,H)in zip(a,b,T))
            if value.denominator==1:g[i].add(j);g[j].add(i)
        for K in cliques(g):
            total+=1
            rows=[[F(1)]+[z[1]for z in V[i][0]]+[V[i][2]]for i in K]
            b=[F(1)]+means+[F(0)]
            if within(rows,b) and consistent(rows,b):
                assert label=='Four 15s, nine triples and connected odd' and ref==F(2,29)
                sign=next(e for _,a,c,e in rows if a==0 and c==F(1,3))
                assert abs(sign)==1
                U={(int(a*23),int(c*3),int(2*e*sign))for _,a,c,e in rows}
                assert all(a*23==int(a*23) and c*3==int(c*3) and 2*e*sign==int(2*e*sign)for _,a,c,e in rows)
                assert U<={(0,1,2),(0,5,-2),(-2,3,-1),(2,3,1),(21,0,-1),(17,0,-3),(25,0,1)}
                assert b[1]*N*23==1644 and b[2]*N==48
                # Elimination: x-y=72, m=a+b+c=84, z+w<=24.
                delta=(23*(180-48)-1644)/(F(46,3)+4)
                m=180-48-F(2,3)*delta
                assert (delta,m)==(72,84)
                assert -(m-2*delta+24)/2>33//2
                # A 17/23 row necessarily has a=1 and two negative leaves.
                L=[(a,t)for a in range(4)for t in range(-3,4)if 42*a+4*t==34]
                assert L==[(1,-2)]
                assert 2-F(18,46)>1
                rejected_leaf+=1
                continue
    print('  square classes',len(S),'; pass means',len(keep),'; maximal cliques',total,'; additional leaf rejections',rejected_leaf,'; no survivors')
    assert rejected_leaf==(2 if label.startswith("Four 15s, nine") else 0)
