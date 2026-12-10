#!/usr/bin/env python3
"""Exact finite fixtures for moving affine relations and tensor cross sums."""
from fractions import Fraction as Q
from random import Random
from verify_finite_lemmas import inv


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def solve_columns(a, y):
    g = [[dot(x, z) for z in a] for x in a]
    b = [dot(x, y) for x in a]
    return [dot(x, b) for x in inv(g)]


def linear(a, c):
    return [dot(x, c) for x in zip(*a, strict=True)]


def project(w, x):
    if not w:
        return x
    return [a-b for a, b in zip(x, linear(w, solve_columns(w, x)), strict=True)]


def verify_lifts(rng):
    runs = 0
    for discarded in range(4):
        for dim in range(1, 7):
            n = discarded + dim
            eye = [[Q(int(i == j)) for j in range(n)] for i in range(n)]
            w0, axes = eye[:discarded], eye[discarded:]
            b0 = axes + [[-sum(u) for u in zip(*axes, strict=True)]]
            f0 = [[Q(0)]*discarded + [Q(rng.randint(-3, 3), 2) for _ in axes]
                  for _ in range(5)]
            lam = [Q(rng.randint(-3, 3), 3) for _ in f0]
            def augment(a):
                return [[Q(1)]+row for row in a]
            def lift(b, f):
                y = [-v for v in linear(augment(f), lam)]
                c = solve_columns(augment(b), y)
                assert linear(augment(b), c) == y
                assert sum(c) + sum(lam) == 0
                return c
            c0 = lift(b0, f0)
            for denom in (16, 64, 256, 1024):
                def perturb(a):
                    return [[v+Q(rng.randint(-2, 2), denom) for v in row] for row in a]
                w = perturb(w0)
                b = [project(w, x) for x in perturb(b0)]
                f = [project(w, x) for x in perturb(f0)]
                assert all(dot(x, y) == 0 for x in w for y in b+f)
                c = lift(b, f)
                target = [-v for v in linear(augment(f), lam)]
                residual = [x-y for x, y in zip(target, linear(augment(b), c0), strict=True)]
                assert linear(augment(b), [x-y for x, y in zip(c,c0,strict=True)]) == residual
                runs += 1
    return runs


def verify_tensor(rng):
    count = 0
    for b in range(1, 5):
        for d in range(1, 6):
            for groups in range(2, 7):
                pairs = [[([Q(rng.randint(-3,3),3) for _ in range(b)],
                           [Q(rng.randint(-3,3),2) for _ in range(d)])
                          for _ in range(3)] for _ in range(groups-1)]
                def outer(g,x):
                    return [a*z for a in g for z in x]
                flat = [outer(g,x) for group in pairs for g,x in group]
                neg = [-sum(x) for x in zip(*flat, strict=True)]
                pairs += [[([Q(int(i==j)) for j in range(b)], neg[i*d:(i+1)*d])
                           for i in range(b)]]
                totals = [[sum(xs) for xs in zip(*(outer(g,x) for g,x in group), strict=True)]
                          for group in pairs]
                assert all(sum(x)==0 for x in zip(*totals, strict=True))
                cross = sum(dot(g,h)*dot(x,y) for i, u in enumerate(pairs)
                            for v in pairs[i+1:] for g,x in u for h,y in v)
                assert cross == sum(dot(x,y) for i,x in enumerate(totals) for y in totals[i+1:])
                assert 2*cross == -sum(dot(x,x) for x in totals)
                count += 1
    return count


if __name__ == '__main__':
    rng=Random(731926)
    print(f"PASS {verify_lifts(rng)} exact residual and affine-lift fixtures, "
          f"{verify_tensor(rng)} grouped cross-tensor fixtures")
