#!/usr/bin/env python3
"""Enumerate unordered nonzero planar integer quadruples in [-2,2]^2."""
from itertools import combinations, product

def dot(a,b):
    return a[0]*b[0] + a[1]*b[1]

def det(a,b):
    return a[0]*b[1] - a[1]*b[0]

rays = [a for a in product(range(-2,3), repeat=2) if a != (0,0)]
count = accepted = 0
for Z in combinations(rays, 4):
    count += 1
    if any(dot(x,y)>0 for x,y in combinations(Z,2)):
        continue
    accepted += 1
    for i,a in enumerate(Z):
        remaining = Z[:i] + Z[i+1:]
        opp = [x for x in remaining if det(a,x)==0 and dot(a,x)<0]
        assert len(opp)==1
        r,s = (x for x in remaining if x!=opp[0])
        assert dot(a,r)==dot(a,s)==det(r,s)==0 and dot(r,s)<0
print(f"PASS {count} quadruples; all {accepted} nonacute crosses verified from every base ray")

from fractions import Fraction as Q
checks = 0
for ab, ac, ad, ae in product(range(-1,2), repeat=4):
    values = ((ab, ac), (ad, ae))
    for a, b in product((Q(0), Q(1,3), Q(1)), repeat=2):
        A, B = (a, 1-a), (b, 1-b)
        x, y = max(product(range(2), repeat=2), key=lambda ij: values[ij[0]][ij[1]])
        assert sum(A[i]*B[j]*values[i][j] for i,j in product(range(2), repeat=2)) <= values[x][y]
        for c, d in product(range(2), repeat=2):
            edges = ((x,y+2), (c,4), (d+2,4))
            assert all(i!=j for i,j in edges)
            assert len({frozenset(e) for e in edges})==3
        checks += 1
print(f"PASS {checks} exact cross pair maxima, each with all four residual anchor choices")
