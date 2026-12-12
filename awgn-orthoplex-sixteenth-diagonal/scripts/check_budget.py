#!/usr/bin/env python3
"""Exact integer budgets and excess partitions; no geometric feasibility claim."""
from itertools import product

gap = 16
rows = [(d,e,b) for d,e,b in product(range(9), range(17), range(17)) if 2*d+e+b==gap]
assert len(rows)==81
assert [(e,b) for d,e,b in rows if d==8]==[(0,0)]
for d,e,b in rows:
    if d>=2 and b>0:
        assert 4<=gap-b<=15

def comps(n):
    return [()] if not n else [(a,)+r for a in range(1,n+1) for r in comps(n-a)]

for d,e,p,c in ((5,6,11,32),(6,4,5,8),(7,2,2,2),(8,0,1,1)):
    assert (d,e,0) in rows
    part=sorted({tuple(sorted(x)) for x in comps(e)})
    assert len(part)==p and len(comps(e))==c
    print(f"rank {d}: excess {e}; {p} partitions; {c} compositions")
print("PASS: 81 integer budgets; exact rank-eight all-pairs budget")
