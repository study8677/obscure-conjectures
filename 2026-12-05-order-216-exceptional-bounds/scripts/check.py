"""Exact low-norm E6 and E8 root and dual-vector checks."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from root_data import root_data, dot, matvec, low_dual

def dominant(H,sc,limit):
    for k in product(*(range(1+isqrt(int(limit*sc//H[i][i]))) for i in range(len(H)))):
        q=F(dot(k,matvec(H,k)),sc)
        if 0<q<=limit:
            yield k,q

for r in (6,7,8):
    A,sc,H,R=root_data(r)
    assert min(q for _,q in dominant(H,sc,2))=={6:F(4,3),7:F(3,2),8:2}[r]
    if r==7: continue
    dual=low_dual(A,sc,H)
    for k,q in dominant(H,sc,F(17,2) if r==6 else 2):
        S=[a for a in R if dot(a,k)==1]
        G=[[dot(a,matvec(A,b))==1 for b in S] for a in S]
        deg=[sum(row) for row in G]
        if r==6:
            m=max(deg,default=0)
            print('E6',k,str(q),'slice',len(S),'maxdeg',m)
            if q!=F(4,3):
                assert m<10
                continue
            assert len(S)==16 and set(deg)=={10}
            # Minimum high degree forces the entire connected slice.
            touched={0}
            while (more:={j for i in touched for j in range(16) if G[i][j]})-touched:
                touched|=more
            assert len(touched)==16
            for i in range(16):
                assert sum(G[i][j] and G[i][h] and G[j][h] for j in range(16) for h in range(j))==30
            c=Counter()
            for p,(_,norm) in dual.items():
                values=[dot(a,p) for a in S]
                if max(values,default=0)!=1 or min(values)<0:
                    continue
                c[str(norm),sum(values)]+=1
                if sum(values)==8:
                    assert all(sum(a and b for a,b in zip(row,values))==6 for x,row in zip(values,G) if x)
            assert c=={('4/3',8):10,('4/3',16):1}
            print(' E6 low projections:',sorted(c.items()))
        else:
            assert q==2 and len(S)==56
            z=tuple(F(x,sc) for x in matvec(H,k))
            assert z in R
            for a in S:
                b=tuple(x-y for x,y in zip(z,a))
                assert b in S and b!=a and dot(a,matvec(A,b))==-1
            assert all(q==2 for p,(_,q) in dual.items() if any(p))
            print('E8',k,'28 paired slice roots; nonzero short dual vectors are roots')
