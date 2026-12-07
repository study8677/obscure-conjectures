#!/usr/bin/env python3
"""Independent exact replay of the rank-10 arithmetic and size search."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt

for M,S in [(35,30),(39,34)]:
    C=Fraction(325,M)
    assert C-Fraction(10,4)<8
    assert all(M*p>2*S+(M-S)*p*p/C for p in (2,3))
    print(f"{M=} axis_values=(0,1)")

def missing(a,b):
    return max(0,(a*b-isqrt(a*b*(4-a)*(4-b))+1)//2)

for L,B in [(32,488),(36,684)]:
    assert 95+10+6*(L-21)+comb(L-20,2)<(B+20)//2
    N=L-18
    maximum=-1
    equality=Counter()
    for g in product(range(5),repeat=7):
        for k in range(4):
            z=N-sum(g)-k
            if z not in (0,1):
                continue
            loss=sum(missing(a,b) for a,b in combinations(g,2))
            T=78+8*k+4*sum(g[:3])+6*sum(g[3:])+comb(N,2)-loss
            maximum=max(maximum,T)
            if T>=(B+18)//2:
                equality[(tuple(sorted(g[:3])),tuple(sorted(g[3:])),k,z,loss)]+=1
    assert maximum=={32:253,36:327}[L]
    assert equality==({((0,1,2),(2,2,2,2),3,0,0):6,
                       ((1,1,1),(2,2,2,2),3,0,0):1} if L==32 else {})
    print(f"{L=} {maximum=} required={(B+18)//2} equality={dict(equality)}")
