from itertools import combinations,product
from fractions import Fraction as F
from math import comb
parts=[(8,()),(10,(10,)),(10,(7,3)),(10,(6,4)),(10,(5,5)),(10,(4,3,3))]
for n,cycles in parts:
    omit=set(); k0=0
    for k in cycles:
        omit|={tuple(sorted((k0+j,k0+(j+1)%k))) for j in range(k)}
        k0+=k
    B=[e for e in combinations(range(n),2) if e not in omit]
    assert all(sum(i in e for e in B)==7 for i in range(n))
    assert all(any(tuple(sorted((i,w))) in B and tuple(sorted((j,w))) in B
                   for w in range(n) if w not in (i,j)) for i,j in combinations(range(n),2))
    assert any((i,j) in B and (i,w) in B and (j,w) in B for i,j,w in combinations(range(n),3))
    E=[{j for j,e in enumerate(B) if e!=v and set(e)&set(v)} for v in B]
    M=set()
    for bits in product((0,1),repeat=n):
        if min(bits):continue
        for a in map(F,(-1,F(-1,2),0,F(1,2))):
            v=[a+x for x in bits]
            if sum(x*x for x in v)>3:continue
            vals=[v[i]+v[j] for i,j in B]
            if any(x not in (0,1) for x in vals):continue
            mask=frozenset(i for i,x in enumerate(vals) if x)
            if mask and len(mask)<=27 and all(len(E[i]&mask)<=19 for i in mask):M.add(mask)
    fails=[]
    for i,N in enumerate(E):
        assert len(N)==12
        e=sum(len(N&E[j]) for j in N)//2
        c=16*max((len(N&m) for m in M if i in m),default=-1000)
        U=e+min(c+comb(16,2),(c+304)//2,304)
        if U<283:fails.append((i,U))
    assert fails
    print(n,cycles,len(M),'first failing marked edge',fails[:1])
