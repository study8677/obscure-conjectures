from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter
from math import comb

def run(big,missing):
    R=len(missing);B=len(big)
    edges=[(i,j) for i in range(R) for j in range(B) if missing[i]!=j]
    E={v:{u for u in edges if v!=u and (u[0]==v[0] or u[1]==v[1])} for v in edges}
    assert [sum(v[1]==j for v in edges) for j in range(B)]==big
    masks=[];cnt=Counter()
    for y in product((0,1),repeat=B):
        if min(y):continue
        opt=[sorted(set.intersection(*({-y[j],1-y[j]} for j in range(B) if j!=z))) for z in missing]
        if max(y)==0:
            low=[]
            for r in range(37//4+1):
                if r-F(r*r,R+B)>3:continue
                for U in combinations(range(R),r):
                    Q=set(U);low.append(tuple(int(i in Q) for i in range(R)))
        else:low=product(*opt)
        for x in low:
            cnt['potential']+=1
            v=x+y
            norm=sum(t*t for t in v)-F((sum(x)-sum(y))**2,R+B)
            if norm>3:continue
            M=frozenset((i,j) for i,j in edges if x[i]+y[j]==1)
            if len(M)>37:continue
            if any(len(E[h]&M)>23 for h in M):continue
            masks.append(M)
    masks=set(masks)
    fails=[]
    for v,N in E.items():
        m=len(N);k=38-m;T=481-k//2
        assert k%2==0
        e=sum(len(N&E[u]) for u in N)//2;need=max(T-e-comb(k,2),2*(T-e)-23*k)
        Rcap=(4-1)*min(k,28-(4-2))
        Bcap=(big[v[1]]-1)*min(k,28-(big[v[1]]-2))
        bits=set()
        for M in masks:
            if v not in M:continue
            r=sum(u[0]==v[0] for u in N&M)
            s=sum(u[1]==v[1] for u in N&M)
            cap=min(23,r+s+min(k-1,37-len(M)))
            bits.add((r,s,23-cap))
        states={(0,0):0}
        for _ in range(k):
            nxt={}
            for (u,w),p in states.items():
                for r,s,q in bits:
                    if u+r>Rcap or w+s>Bcap or p+q>102-4*k:continue
                    z=(u+r,w+s)
                    nxt[z]=min(nxt.get(z,1000),p+q)
            states=nxt
        if not any(r+s>=need and 28*m-2*e-r-s+q<=102-4*k for (r,s),q in states.items()):
            fails.append(v)
    assert fails
    print(big,'masks',len(masks),'fails',fails[:1])
for B in (12,22):
 run([B]*4,[-1]*B)
big=[12,22,22,24,24]
run(big,[j for j,B in enumerate(big) for _ in range(26-B)])
