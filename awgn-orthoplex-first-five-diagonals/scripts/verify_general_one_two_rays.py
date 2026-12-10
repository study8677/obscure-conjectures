#!/usr/bin/env python3
"""Exact finite fixtures for the one-heavy and independent two-heavy branches.

The two-dimensional transverse scaled midpoints have one or two lengths
growing as q at scales T=q**2. This checks finite pair counts, the exact
clipped-linear energy, support signs and the explicit finite residual
error bound in these unit-code fixtures. It does not check the full
mixed-scale transfer or any claim about arbitrary axes or opposite rays.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random

from verify_general_bounded_fourth import configuration
from verify_planar_axis_certificate import dot


def kept_half_plane(z):
    pos = [i for i in range(len(z)) if z[i][1] >= 0]
    neg = [i for i in range(len(z)) if z[i][1] < 0]
    if not pos or not neg:
        return list(combinations(range(1, len(z)), 2))
    a = max(pos, key=lambda i:z[i][1])
    b = min(neg, key=lambda i:z[i][1])
    return (list(combinations(pos, 2)) + list(combinations(neg, 2))
            + [(i,j) for i in pos if i != a for j in neg if j != b])


def verify(z, r, edges, q):
    k = len(z)-2
    assert len({tuple(sorted(e)) for e in edges}) == len(edges) == k*(k-1)//2
    assert all(i != j and r <= i < len(z) and r <= j < len(z) for i,j in edges)
    assert sum(dot(z[i],z[j]) for i,j in edges) >= 0
    scaled = [(q*a,q*b) if i < r else (a,b) for i,(a,b) in enumerate(z)]
    T = q*q
    x,y,w = configuration(scaled,T)
    assert all(dot(w[i],w[j]) <= 0 for i in range(r) for j in range(i+1,len(w)))
    if r == 2:
        assert all(dot(w[i],w[j]) >= 0 for i,j in edges)
    # Axes are supported on distinct coordinates, so for each site pair
    # in different blocks the dot product is exactly the center score.
    full = 8*sum(max(0,1+dot(w[i],w[j])) for i,j in combinations(range(len(w)),2))
    full += 2*sum(max(0,1+T*T*sum(a*b for a,b in zip(u,v))) for u,v in zip(x,y))
    s = sum(dot(w[i],w[j]) for i,j in edges)
    error = sum(abs(dot(z[i],z[j]))*(dot(z[i],z[i])+dot(z[j],z[j]))/(4*T*T)
                for i,j in edges)
    assert full >= 8*len(edges)+8*s
    assert full >= 4*k*(k-1)-8*error


def main():
    rng, count = Random(185980), Counter()
    for k in range(3,15):
        for _ in range(12):
            finite = [(Q(-rng.randrange(9),3), Q(rng.randrange(-9,10),3)) for _ in range(k+1)]
            edges = [(i+1,j+1) for i,j in kept_half_plane(finite)]
            for q in (3,10,37):
                verify([(Q(1),Q(0))]+finite,1,edges,q)
                count[1] += 1

            finite = [(Q(-rng.randrange(9),3),Q(-rng.randrange(9),3)) for _ in range(k)]
            finite = [(a,a+b) for a,b in finite]
            edges = list(combinations(range(2,k+2),2))
            for q in (3,10,37):
                verify([(Q(1),Q(0)),(Q(-1),Q(1))]+finite,2,edges,q)
                count[2] += 1
    print(f"PASS {count[1]} one-heavy and {count[2]} two-independent-heavy rational unit codes, k=3--14")


if __name__ == "__main__":
    main()
