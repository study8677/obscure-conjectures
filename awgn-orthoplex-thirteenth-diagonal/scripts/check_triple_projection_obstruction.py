#!/usr/bin/env python3
"""Exact witness against naive termwise singleton-style projection of a triple."""
from fractions import Fraction as Q
from itertools import combinations


def dot(a, b):
    return sum(x*y for x, y in zip(a,b))


u=(Q(1),Q(0),Q(0))
v=(Q(-3,5),Q(4,5),Q(0))
w=(Q(-3,5),Q(-4,5),Q(0))
z=(Q(0),Q(1),Q(0))
weights=(Q(3,8),Q(5,16),Q(5,16))
assert sum(weights)==1 and min(weights)>0
assert all(sum(c*a[j] for c,a in zip(weights,(u,v,w)))==0 for j in range(3))
assert all(dot(a,b)<0 for a,b in combinations((u,v,w),2))
for t in (1,2,3,4,7,16,32,100):
    a=Q(1,t*t)
    x=(Q(0),2*a/(1+a*a),(1-a*a)/(1+a*a))
    assert all(dot(y,y)==1 for y in (u,v,w,x,z))
    assert all(t*t*dot(b,c)<=2 for b,c in combinations((u,v,w,x),2))
    assert dot(u,x)==0
    assert tuple(v[j]-dot(u,v)*u[j] for j in range(3))==tuple(Q(4,5)*zj for zj in z)
    assert t*t*dot(z,x)-t*t*dot(v,x)==Q(2,5)/(1+a*a)
    assert t*t*dot(z,x)-t*t*dot(v,x)>=Q(1,5)
print("PASS: 8 exact triples; the scale-adjusted score increases by at least 1/5")
