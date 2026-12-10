#!/usr/bin/env python3
"""Deterministic exact-rational fixtures for inverse clipping and projection correction."""
from fractions import Fraction as Q
from random import Random

from verify_finite_lemmas import inv


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def mv(a, x):
    return [dot(row, x) for row in a]


def mm(a, b):
    return [[dot(row, col) for col in zip(*b, strict=True)] for row in a]


def main():
    rng = Random(260825805)
    tested = 0
    for n in range(1, 9):
        for trial in range(8):
            for h in (2, 3, 5, 9, 17):
                t = Q(h * h)
                a = [[Q() for _ in range(n)] for _ in range(n)]
                for i in range(n):
                    for j in range(i):
                        r = rng.randint(-6, 6)
                        a[i][j] = a[j][i] = Q(r, h if r < 0 else h * h)
                for i in range(n):
                    a[i][i] = 1 + sum(map(abs, a[i]))
                assert all(a[i][i] > sum(abs(a[i][j]) for j in range(n) if j != i)
                           for i in range(n))
                z = [[a[i][j] if i == j else min(a[i][j], Q())
                      for j in range(n)] for i in range(n)]
                ai, zi = inv(a), inv(z)
                assert all(x >= 0 for row in zi for x in row)
                assert all(x > 0 for x in mv(z, [Q(1)] * n))
                delta = [[z[i][j] - a[i][j] for j in range(n)] for i in range(n)]
                change = mm(mm(ai, delta), zi)
                b = max(abs(x) for mat in (ai, zi) for row in mat for x in row)
                c = Q(6)
                d = n * n * b * c * b
                for i in range(n):
                    for j in range(n):
                        assert ai[i][j] - zi[i][j] == change[i][j]
                        assert abs(t * change[i][j]) <= d
                        assert t * ai[i][j] >= -d
                u, v = ([Q(r, h if r < 0 else h * h)
                         for r in (rng.randint(-6, 6) for _ in range(n))]
                        for _ in range(2))
                width = max(map(abs, u + v))
                entry_floor = -b * c * width - d * width * width
                assert all(t * ai[i][j] * u[i] * v[j] >= entry_floor
                           for i in range(n) for j in range(n))
                assert t * dot(u, mv(ai, v)) >= n * n * entry_floor
                tested += 1
    print(f"PASS {tested} exact clipping, inverse-difference, and projection-correction fixtures")


if __name__ == "__main__":
    main()
