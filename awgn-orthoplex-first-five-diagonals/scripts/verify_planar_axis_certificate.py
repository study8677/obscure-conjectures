#!/usr/bin/env python3
"""Exact replay of finite axis separation and the at-least-size pair selector.

Checks chosen directions, three-point positive dependencies, unordered edge
identity, cardinality, and total score. It does not verify the AWGN receiver,
unbounded sequences, or continuous asymptotics.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

Q = Fraction


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1]


def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]


def certificate(z, ids):
    a = ids[0]
    p = z[a]
    length = dot(p, p)
    if not length:
        return "zero", ((a, 1),)
    x = {i: dot(p, z[i]) for i in ids}
    y = {i: cross(p, z[i]) for i in ids}
    for i in ids:
        if y[i] == 0 and x[i] <= 0:
            return "axis", ((a, -x[i]), (i, length))
    upper = [i for i in ids if y[i] > 0]
    lower = [i for i in ids if y[i] < 0]
    for i, j in product(upper, lower):
        crossing = x[i]*(-y[j]) + x[j]*y[i]
        if crossing <= 0:
            return "crossing", ((a, -crossing), (i, length*(-y[j])), (j, length*y[i]))
    if upper:
        slope = max(-x[i]/y[i] for i in upper)
    elif lower:
        slope = min(x[i]/(-y[i]) for i in lower)
    else:
        slope = Q(0)
    return "half-plane", (p[0]-slope*p[1], p[1]+slope*p[0])


def check_certificate(z, ids, case, witness):
    if case == "half-plane":
        assert dot(witness, witness) > 0
        assert all(dot(witness, z[i]) >= 0 for i in ids)
    else:
        assert len(witness) <= 3
        assert all(i in ids and w >= 0 for i, w in witness)
        assert sum(w for _, w in witness) > 0
        assert all(sum(w*z[i][j] for i, w in witness) == 0 for j in range(2))


def choose(z, ids, counts):
    if len(ids) <= 3:
        return []
    case, witness = certificate(z, ids)
    counts[case] += 1
    check_certificate(z, ids, case, witness)
    if case == "half-plane":
        val = {i: cross(witness, z[i]) for i in ids}
        pos = [i for i in ids if val[i] >= 0]
        neg = [i for i in ids if val[i] < 0]
        if not pos or not neg:
            return list(combinations(ids[1:], 2))
        p, n = max(pos, key=val.get), min(neg, key=val.get)
        return (list(combinations(pos, 2)) + list(combinations(neg, 2))
                + list(product((i for i in pos if i != p), (j for j in neg if j != n))))
    support = {i for i, _ in witness}
    outside = [i for i in ids if i not in support]
    star = lambda i: sum(dot(z[i], z[j]) for j in outside)
    pivot = max(support, key=star)
    assert star(pivot) >= 0
    return choose(z, [i for i in ids if i != pivot], counts) + [(pivot, j) for j in outside]


def check(z, totals):
    z = [tuple(map(Q, p)) for p in z]
    pairs = choose(z, list(range(len(z))), totals)
    assert all(0 <= i < len(z) and 0 <= j < len(z) and i != j for i, j in pairs)
    assert len({tuple(sorted(e)) for e in pairs}) == len(pairs)
    assert 2*len(pairs) >= max(0, len(z)-2)*max(0, len(z)-3)
    assert sum(dot(z[i], z[j]) for i, j in pairs) >= 0


def main():
    rng, totals, n = Random(624109), Counter(), 0
    fixtures = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, 1)]
    for z in product(fixtures, repeat=4):
        check(z, totals)
        n += 1
    for size in range(3, 26):
        for _ in range(96):
            z = [(Q(rng.randint(-24, 24), rng.randint(1, 12)),
                  Q(rng.randint(-24, 24), rng.randint(1, 12))) for _ in range(size)]
            check(z, totals)
            n += 1
    assert set(totals) == {"zero", "axis", "crossing", "half-plane"}
    print(f"PASS {n} exact rational lists at cardinalities 3--25")
    print("PASS certificates by branch:", ", ".join(f"{k} {totals[k]}" for k in sorted(totals)))


if __name__ == "__main__":
    main()
