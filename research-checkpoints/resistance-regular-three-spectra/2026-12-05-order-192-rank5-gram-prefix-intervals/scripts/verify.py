"""Independent exact checks of the integer interval and norm-prefix identity."""
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

cases=0
for a,b,c in product(range(1,12),range(-13,14),range(-18,19)):
    d=b*b-a*c
    domain=range(-48,49)
    if d<0:
        quick=[]
    else:
        s=isqrt(d)
        l=-(-(-s-b)//a)
        u=(s-b)//a
        quick=[x for x in domain if l<=x<=u]
    direct=[x for x in domain if a*x*x+2*b*x+c<=0]
    assert direct==quick
    cases+=1

rng=Random(701615)
identities=0
for i in range(512):
    # A random integer triangular factor generates a positive-definite Gram.
    U=[[0 if j<k else (rng.randrange(1,7) if j==k else rng.randrange(-3,4)) for j in range(5)] for k in range(5)]
    G=[[sum(U[i][k]*U[i][l] for i in range(5)) for l in range(5)] for k in range(5)]
    z=[Fraction(rng.randrange(-8,9),rng.randrange(1,6)) for _ in range(5)]
    w=[sum(a*b for a,b in zip(row,z)) for row in G]
    total=sum(a*b for a,b in zip(w,z))
    for k in range(1,5):
        M=[[Fraction(x) for x in G[i][:k]]+[w[i]] for i in range(k)]
        for j in range(k):
            diag=M[j][j]
            assert diag>0
            M[j]=[x/diag for x in M[j]]
            for i in range(k):
                if i!=j:
                    f=M[i][j]
                    M[i]=[x-f*y for x,y in zip(M[i],M[j])]
        p=[row[-1] for row in M]+[Fraction(0)]*(5-k)
        lower=sum(a*b for a,b in zip(p,w))
        e=[x-y for x,y in zip(z,p)]
        quad=sum(sum(a*b for a,b in zip(row,e))*e[i] for i,row in enumerate(G))
        assert total-lower==quad and quad>=0
        identities+=1
assert (cases, identities)==(10989,2048)
print(f'{cases} exhaustive integer interval fixtures; {identities} exact rational projection identities')
