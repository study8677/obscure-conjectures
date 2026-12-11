#!/usr/bin/env python3
"""Exact finite fixture replay, not an AWGN proof or a search for all circuits."""
from fractions import Fraction as F
from itertools import product
from verify_guard_family_calibration import add, mix, scale, solve


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def rank_rows(rows):
    work = [list(r) for r in rows]
    p = 0
    for j in range(len(work[0])):
        k = next((k for k in range(p, len(work)) if work[k][j]), None)
        if k is None:
            continue
        work[p], work[k] = work[k], work[p]
        for i in range(p+1, len(work)):
            q = work[i][j]/work[p][j]
            work[i] = [x-q*y for x,y in zip(work[i],work[p],strict=True)]
        p += 1
    return p


def run(d, mask, mode, n):
    std = [tuple(F(i == j) for j in range(d)) for i in range(d)]
    # Independent, nonacute guard frame.  Block-diagonal Gram across distinct
    # selected components allows fixture cases with a genuinely untouched guard.
    guards = [add(std[i],scale(-F(1,n),std[i-1])) if i and (i+mode)%3 else std[i] for i in range(d)]
    assert rank_rows(guards) == d
    assert all(dot(x,y)<=0 for i,x in enumerate(guards) for j,y in enumerate(guards) if i!=j)
    a = [F((i+1)*n, mode+2) if (mask>>i)&1 else F(0) for i in range(d)]
    b = [F(i+mode+1,n) if ((mask+mode)>>i)&1 else F(0) for i in range(d)]
    if not any(b):
        b[-1] = F(1,n)
    x, y = scale(-1,mix(a,guards)),scale(-1,mix(b,guards))
    r,s = F(mode+1,n),F(n,n+1)
    u = [r*p+s*q for p,q in zip(a,b,strict=True)]
    assert add(scale(r,x),scale(s,y),mix(u,guards)) == (0,)*d
    assert solve(guards,scale(-1,y))==b
    active = [i for i in range(d) if u[i]>0]
    support = [i for i,c in enumerate(b) if c>0]
    assert set(support) <= set(active)
    assert mix([1]+[b[i] for i in support],[y]+[guards[i] for i in support]) == (0,)*d
    assert rank_rows([y]+[guards[i] for i in support]) == len(support)


if __name__ == "__main__":
    rows = [(d,m,k,n) for d in (3,4) for m,k,n in product(range(1,2**d),range(1,6),range(7,27))]
    for row in rows:
        run(*row)
    print(f"{len(rows)} exact guard-support dependency fixtures passed")
