"""Exact regression of regular-frame correction and normalized score bound.

These synthetic matrices check finite algebra, not the compactness or energy proof.
"""
from fractions import Fraction as F
from hashlib import sha256
from random import Random

def solve(rows, rhs):
    a = [list(row) + [rhs[i]] for i,row in enumerate(rows)]
    n = len(a)
    for j in range(n):
        i = next(i for i in range(j,n) if a[i][j])
        a[i],a[j] = a[j],a[i]
        x=a[j][j]
        a[j]=[v/x for v in a[j]]
        for k in range(n):
            if k!=j:
                a[k]=[x-a[k][j]*y for x,y in zip(a[k],a[j])]
    return [row[-1] for row in a]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

rng=Random(72420)
h=sha256()
for t in range(1400):
    E=F(1,15+t)
    a,b = (-F(rng.randrange(1,6),30) for _ in range(2))
    # Fixed negative entries with a third possibly positive entry O(s^-1).
    s=1/(E**3)
    c=F(rng.randrange(-10,3),s)
    G=[[F(1),a,c],[a,F(1),b],[c,b,F(1)]]
    K=F(2)
    u=[F(rng.randrange(-9,0))*E if rng.randrange(2) else F(rng.randrange(3))/s for _ in range(3)]
    v=[F(rng.randrange(-9,0))*E if rng.randrange(2) else F(rng.randrange(3))/s for _ in range(3)]
    assert max(s*c,*[s*x for x in u+v])<=K
    q=solve(G,v)
    assert [dot(row,q) for row in G]==v
    val=s*dot(u,q)
    # Lagging mixed-sign terms tend to zero: this finite uniform bound
    # is deliberately loose and checked independently by rational arithmetic.
    assert val>=-1000*E
    # Exercise the signed normalization inequality across arbitrary x,
    # including x unbounded below. Positive inverse corrections skew p.
    e=F(rng.randrange(1,100),200)
    p=1-e*F(rng.randrange(1,100),100)
    x=K-rng.randrange(10000)*E
    y=(x+e)/p
    assert F(1,2)<=p<=1 and 1-e<=p and x<=K and p*y<=x+e
    assert y<=x+2*(K+1)*e
    h.update(f"{val};{p};{x};{y}|".encode())
print("PASS 1400 exact regular-frame solves and 1400 signed-normalization limits:",h.hexdigest())
