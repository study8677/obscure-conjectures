#!/usr/bin/env python3
"""Independent exact regressions, not a complete geometric face enumerator."""
import json
from fractions import Fraction as Q
from itertools import combinations, permutations


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(t, a):
    return tuple(t * x for x in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def theta(a):
    return -a[1], a[0]


def unit(t):
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def carrier(a, b):
    u = sub(a, b)
    return add(a, b), dot(u, u)


def power(C, p):
    c, r = C
    d = sub(p, c)
    return dot(d, d) - r


def regress_crossings():
    vertices = [unit(Q(i, 3)) for i in range(-8, 9)] + [(Q(-1), Q(0))]
    assert all(dot(v, v) == 1 for v in vertices)
    assert len(set(vertices)) == 18
    checked = 0
    for i, j, k in permutations(vertices, 3):
        A, B = carrier(i, j), carrier(i, k)
        p = mul(2, i)
        assert power(A, p) == power(B, p) == 0
        v = sub(p, B[0])
        w = sub(B[0], A[0])
        K, D = dot(w, v), dot(w, theta(v))
        assert D
        t = min(Q(1, 2), abs(D) / (2 * (1 + abs(K))))
        u = mul(2*t / (1+t*t), sub(theta(v), mul(t, v)))
        z = mul(-2*t / (1+t*t), add(theta(v), mul(t, v)))
        q, r = add(p, u), add(p, z)
        assert power(B, q) == power(B, r) == 0
        assert power(A, q) * power(A, r) < 0
        checked += 1
    return checked


def regress_labels():
    FIXED_CENTER = None
    def carrier_id(i, j, n):
        if (i-j) % n * 2 == n:
            return FIXED_CENTER
        return tuple(sorted((i, j)))

    def rotate(c, k, n):
        if c is FIXED_CENTER:
            return c
        return carrier_id(*((i+k) % n for i in c), n)

    checks = swaps = 0
    for n in range(3, 66):
        labels = {carrier_id(i, j, n) for i, j in combinations(range(n), 2)}
        for k in range(1, n):
            for a in labels:
                b = rotate(a, k, n)
                assert b in labels
                if a == b:
                    assert a is FIXED_CENTER
                elif rotate(b, k, n) == a:
                    assert a is not FIXED_CENTER and b is not FIXED_CENTER and 2*k == n
                    swaps += 1
                checks += 1
    return checks, swaps


if __name__ == "__main__":
    crossings = regress_crossings()
    labels, swaps = regress_labels()
    print(json.dumps({"exact_ordered_rational_triples": crossings,
                      "label_order_min": 3, "label_order_max": 65,
                      "nonidentity_label_rotations_checked": labels,
                      "ordered_two_carrier_swaps": swaps}, sort_keys=True))
