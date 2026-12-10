#!/usr/bin/env python3
"""Exact finite replay of the selected-site lower bound for bounded paired codes.

Uses rational unit antipodal-axis pairs with a shared two-coordinate
midpoint, the clipped-linear function, and three finite scales. Checks
the permitted score error and ordered site counting, not all configurations,
the uniform asymptotic theorem, the receiver transfer, or unbounded regimes.
"""
from fractions import Fraction as Q
from random import Random

from verify_planar_axis_certificate import choose, dot
from collections import Counter


def dot_nd(a, b):
    return sum(x*y for x, y in zip(a, b))


def configuration(z, T):
    r = len(z)
    x, y, w = [], [], []
    for i, a in enumerate(z):
        t = tuple(v/(2*T) for v in a)
        norm = dot(t, t)
        scale = (1-norm)/(1+norm)
        transverse = tuple(2*u/(1+norm) for u in t)
        first = [scale if j == i else Q(0) for j in range(r)]
        x.append(tuple(first) + transverse)
        y.append(tuple(-v for v in first) + transverse)
        assert dot_nd(x[-1], x[-1]) == dot_nd(y[-1], y[-1]) == 1
        center = tuple((a+b)/2 for a, b in zip(x[-1], y[-1]))
        assert center[:r] == (Q(0),)*r
        w.append(tuple(T*u for u in center[-2:]))
    return x, y, w


def test(z, T, edges):
    r, k = len(z), len(z)-2
    x, y, w = configuration(z, T)
    sites = x+y
    phi = lambda a: max(Q(0), 1+a)
    full = sum(phi(T*T*dot_nd(sites[i], sites[j]))
               for i in range(2*r) for j in range(2*r) if i != j)
    selected = set()
    for i, j in edges:
        for a in (i, i+r):
            for b in (j, j+r):
                selected.update(((a,b),(b,a)))
    assert len(selected) == 8*len(edges)
    subtotal = sum(phi(T*T*dot_nd(sites[i], sites[j])) for i,j in selected)
    target = sum(dot(w[i],w[j]) for i,j in edges)
    original = sum(dot(z[i],z[j]) for i,j in edges)
    assert 8*len(edges)+8*target <= subtotal <= full
    assert original >= 0
    # 1 - 1/((1+n_i)(1+n_j)) <= n_i+n_j for n_i,n_j >= 0.
    bound = sum(abs(dot(z[i],z[j]))*(dot(z[i],z[i])+dot(z[j],z[j]))/(4*T*T)
                for i,j in edges)
    assert abs(target-original) <= bound
    assert 4*k*(k-1)-8*bound <= full
    return len(selected)


def main():
    rng, checked, terms = Random(202612100630), 0, 0
    for k in range(3, 14):
        for _ in range(9):
            z = [tuple(Q(rng.randint(-5,5), rng.randint(1,3)) for _ in range(2))
                 for _ in range(k+2)]
            edges = choose(z, list(range(len(z))), Counter())
            for T in (2, 20, 200):
                terms += test(z, T, edges)
                checked += 1
    print(f"PASS {checked} exact physical configurations at k=3--13 and T=2,20,200")
    print(f"PASS {terms} selected ordered terms; unit norm, lower bound and explicit score error")


if __name__ == "__main__":
    main()
