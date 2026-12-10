#!/usr/bin/env python3
"""Exact rational codes with a triple and pairs on the fifth diagonal.

Exercises a bounded profile, one heavy ray, and two independent rays.
Verifies unit norms, affine weights, selected unordered edges, and the
finite clipped-linear energy inequality. Uses canonical orthogonal
component bases, not arbitrary moving frames or the general triple branch.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random

from verify_general_one_two_rays import kept_half_plane
from verify_planar_axis_certificate import choose, dot
from verify_general_bounded_fourth import dot_nd


def bases(r):
    u = [tuple(Q(i == j) for i in range(r+1)) for j in range(r+1)]
    triangle = (u[0], tuple((-3*x+4*y)/5 for x,y in zip(u[0],u[1])),
                tuple((-3*x-4*y)/5 for x,y in zip(u[0],u[1])))
    pairs = [(u[j],tuple(-x for x in u[j])) for j in range(2,r+1)]
    return [triangle] + pairs


def test(k, mode, q, rng):
    r = k+2
    if mode == "bounded":
        rows = [tuple(Q(rng.randint(-15,15),4) for _ in range(2)) for _ in range(r)]
        selected = choose(rows, list(range(r)), Counter())
    elif mode == "one-heavy":
        fin = [(Q(-rng.randrange(9),3),Q(rng.randrange(-9,10),3)) for _ in range(r-1)]
        rows = [(Q(q),Q(0))]+fin
        selected = [(i+1,j+1) for i,j in kept_half_plane(fin)]
    else:
        fin = [(Q(-rng.randrange(9),3),Q(-rng.randrange(9),3)) for _ in range(r-2)]
        rows = [(Q(q),Q(0)),(Q(-q),Q(q))]+[(a,a+b) for a,b in fin]
        selected = list(combinations(range(2,r),2))
    assert sum(dot(rows[i],rows[j]) for i,j in selected) >= 0
    assert 2*len(selected) >= k*(k-1)
    assert len(selected) == len(set(tuple(sorted(e)) for e in selected))
    T = q*q
    total_sites = []
    blocks = []
    rescaled = []
    for i, block in enumerate(bases(r)):
        t = tuple(x/(2*T) for x in rows[i])
        t2 = dot(t,t)
        s = (1-t2)/(1+t2)
        tail = tuple(2*x/(1+t2) for x in t)
        cols = [tuple(s*x for x in b)+tail for b in block]
        assert all(dot_nd(x,x)==1 and len(x)==k+5 for x in cols)
        weights = (Q(3,8),Q(5,16),Q(5,16)) if i==0 else (Q(1,2),Q(1,2))
        assert all(0<w<=Q(1,2) for w in weights) and sum(weights)==1
        c = tuple(sum(w*x[j] for w,x in zip(weights,cols)) for j in range(k+5))
        assert c == (Q(0),)*(r+1)+tail
        rescaled.append(tuple(T*x for x in tail))
        blocks.append(list(range(len(total_sites),len(total_sites)+len(cols))))
        total_sites.extend(cols)
    assert len(total_sites)==2*k+5
    score = lambda i,j:T*T*dot_nd(total_sites[i],total_sites[j])
    value = lambda i,j:max(0,1+score(i,j))
    full = sum(value(i,j) for i in range(len(total_sites)) for j in range(len(total_sites)) if i!=j)
    terms = {(a,b) for i,j in selected for a,b in
             [(a,b) for a in blocks[i] for b in blocks[j]]+[(a,b) for a in blocks[j] for b in blocks[i]]}
    assert len(terms)==2*sum(len(blocks[i])*len(blocks[j]) for i,j in selected)
    clipped = sum(value(i,j) for i,j in terms)
    z = sum(dot(rescaled[i],rescaled[j]) for i,j in selected)
    assert 8*(len(selected)+z) <= clipped <= full
    error = sum(abs(dot(rows[i],rows[j]))*(dot(rows[i],rows[i])+dot(rows[j],rows[j]))/(4*T*T)
                for i,j in selected)
    assert 4*k*(k-1)-8*error <= full
    return len(terms)


def main():
    rng, counts, terms = Random(205908149), Counter(), 0
    for k, mode, q in ((k,mode,q) for k in range(3,13)
                       for mode in ("bounded","one-heavy","independent-two-heavy") for q in (2,9,31)):
        for _ in range(6):
            terms += test(k,mode,q,rng)
            counts[mode] += 1
    print("PASS exact fifth-diagonal fixtures:", ", ".join(f"{c} {counts[c]}" for c in sorted(counts)))
    print(f"PASS {terms} distinct selected ordered site terms across those configurations")


if __name__ == "__main__":
    main()
