#!/usr/bin/env python3
"""Exact rational checks of two opposite groups in the fifth diagonal.

These fixtures use a fixed normal plane and zero finite centroids. They check
four-group relabeling, balanced centroids, and the selected-site energy; they
do not replace the moving-plane or Gram-envelope proofs.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from verify_fifth_triangle_finite_sides import bases
from verify_fifth_weighted_frame import dot, mix


def fixture(k, p, seed):
    rng = Random(seed)
    n = k + 2
    T = Q(p**3)
    a, b = rng.choice(((1, 0), (1, 2), (3, 4), (-1, 2)))
    rays = [(a, b), (-a, -b), (-b, a), (b, -a)] + [(0, 0)] * (n - 4)
    order = list(range(n))
    rng.shuffle(order)
    blocks, centroids = [], []
    for i, head in enumerate(bases(n)):
        dx, dy = rays[order[i]]
        r = Q(rng.randint(1, 7) * p, 2 * T)
        x, y = r * dx, r * dy
        u = x*x + y*y
        h = (1-u)/(1+u)
        vertices = [tuple(h*z for z in t) + (2*x/(1+u), 2*y/(1+u)) for t in head]
        assert all(dot(z,z) == 1 for z in vertices)
        w = (Q(3,8), Q(5,16), Q(5,16)) if i == 0 else (Q(1,2), Q(1,2))
        centroids.append(tuple(T*z for z in mix(vertices,w)))
        blocks.append(vertices)

    a0, a1, b0, b1 = [order.index(j) for j in range(4)]
    finite = [order.index(j) for j in range(4,n)]
    for i, j in ((a0,a1), (b0,b1)):
        dim = next(l for l,x in enumerate(centroids[i]) if x != 0)
        m, ell = abs(centroids[i][dim]), abs(centroids[j][dim])
        assert m > 0 and ell > 0
        assert all(x == 0 for x in mix([centroids[i],centroids[j]],[ell/(m+ell), m/(m+ell)]))
    assert all(dot(centroids[i],centroids[j]) == 0 for i,j in product((a0,a1),(b0,b1)))
    assert all(x == 0 for j in finite for x in centroids[j])
    pairs = [(a0,b0)] + [(h,j) for h,j in product((a0,b0),finite)] + list(combinations(finite,2))
    assert len(pairs) == len({tuple(sorted(e)) for e in pairs}) == k*(k-1)//2
    assert all(len(blocks[i])*len(blocks[j]) >= 4 for i,j in pairs)
    terms = [max(Q(0),1+T*T*dot(x,y)) for i,j in pairs for x,y in product(blocks[i],blocks[j])]
    assert 2*sum(terms) >= 4*k*(k-1)
    return 2*len(terms)


def main():
    tests = list(product(range(3,10),(5,11,31,59),range(3)))
    total = sum(fixture(k,p,13_377 + 1024*k + 4*p + s) for k,p,s in tests)
    print(f"PASS {len(tests)} exact four-ray codes, {total} selected ordered site terms")


if __name__ == "__main__":
    main()
