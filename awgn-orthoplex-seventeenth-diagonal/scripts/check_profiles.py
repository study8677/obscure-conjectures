#!/usr/bin/env python3
"""Finite integer profiles and an exact obstruction to a naive projection estimate."""
from fractions import Fraction as F
from itertools import product

d17 = [(d,e,b) for d,e,b in product(range(18), repeat=3) if 2*d+e+b == 17]
assert len(d17) == 90
assert {(e,b) for d,e,b in d17 if d == 8} == {(0,1),(1,0)}
assert {17-b for d,_,b in d17 if d >= 2 and b >= 1} == set(range(4,17))

def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))
x0=(F(1),F(0),F(0)); x1=(-F(3,5),F(4,5),F(0)); x2=(-F(3,5),-F(4,5),F(0))
a=(F(3,8),F(5,16),F(5,16))
assert all(dot(x,x) == 1 for x in (x0,x1,x2))
assert all(dot(x,y) < 0 for x,y in ((x0,x1),(x0,x2),(x1,x2)))
assert all(sum(w*x[i] for w,x in zip(a,(x0,x1,x2),strict=True)) == 0 for i in range(3))
for s in (1,2,10,100,1000,10**6):
    q=F(1,2*s)
    y=(2*q/(1+q*q),F(0),(1-q*q)/(1+q*q))
    assert dot(y,y) == 1 and 0 < s*dot(x0,y) <= 1
    px1=(F(0),F(1),F(0))
    py=(F(0),F(0),F(1))
    assert s*(dot(px1,py)-dot(x1,y)) == F(3,5)/(1+q*q) >= F(12,25)
print("PASS: 90 D17 budgets; regular deletion gives gaps 4–16; exact triangle projection error stays above 12/25")

def partitions(n, least=1):
    if n == 0:
        yield ()
    for p in range(least,n+1):
        for rest in partitions(n-p,p):
            yield (p, *rest)

for d, expected in ((5,15),(6,7),(7,3),(8,1)):
    e = 17-2*d
    got = list(partitions(e))
    assert len(got) == expected == len(set(got))
    assert all(sum(part) == e and tuple(sorted(part)) == part for part in got)
print("PASS: zero-regular excess partition counts at d=5,6,7,8 are 15,7,3,1 (no feasibility assertion)")
