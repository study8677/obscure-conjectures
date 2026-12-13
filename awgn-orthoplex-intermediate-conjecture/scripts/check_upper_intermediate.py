#!/usr/bin/env python3
"""Independent finite rational checks for the upper-bound construction, sampled gaps 1 through 37."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb

def coordinates(k, g, h):
    p = g*h*h
    f = (g-1)*h*h
    for a in range(k):
        for sign in (1,-1):
            yield tuple((sign*(1-p) if i == a else -2*h if i >= k else 0)/(1+p)
                        for i in range(k+g))
    for a in range(k,k+g):
        yield tuple((1-f if i == a else -2*h if i >= k else 0)/(1+f)
                    for i in range(k+g))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

direct_pairs = total = configurations = geometries = 0
for g in (1,2,3,4,7,11,21,22,37):
    for k in (3,4,8,15):
        for b in (8+g,36+g,128+g):
            h=Q(1,b*b)
            p,f=g*h*h,(g-1)*h*h
            xs=list(coordinates(k,g,h))
            assert len(xs)==2*k+g and len(set(xs))==len(xs)
            assert all(dot(x,x)==1 for x in xs)
            predicted=(4*p/(1+p)**2,
                       (-1+6*p-p*p)/(1+p)**2,
                       (-2*h*(1-f)+4*(g-1)*h*h)/((1+p)*(1+f)),
                       (-4*h*(1-f)+4*(g-2)*h*h)/(1+f)**2)
            counts=[0]*4
            for i,j in combinations(range(len(xs)),2):
                t=(0 if i//2!=j//2 else 1) if j<2*k else 2 if i<2*k else 3
                assert dot(xs[i],xs[j])==predicted[t]
                counts[t]+=1
            assert counts==[4*comb(k,2),k,2*k*g,comb(g,2)]
            geometries+=1
            direct_pairs+=sum(counts)
            for s in (Q(b**3),Q(b**3+(b+1)**3,2),Q((b+1)**3)-Q(1,b+1)):
                assert b**3<=s<(b+1)**3 and s*h>=b
                assert 0<=s*predicted[0]<=Q(32*g,b)
                assert all(s*predicted[i]<=-Q(b,2) for i in range(1,4) if counts[i])
                configurations+=1
                total+=sum(counts)
print(f"PASS: {geometries} geometries, {direct_pairs} direct unordered inner products, {configurations} exact scale fixtures, {total} pair-scale incidences.")
