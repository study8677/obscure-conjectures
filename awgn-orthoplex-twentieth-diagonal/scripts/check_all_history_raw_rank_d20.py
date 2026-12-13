#!/usr/bin/env python3
"""Exact, finite fixtures for the all-history raw-circuit normalization.

Checks roles, positivity, independence, balance, outside raw orthogonality,
and all input orderings of explicitly generated rational circuits. It does not
check physical activation, open cases with missing histories, or the AWGN limit.
"""
import itertools
import json
import math
from fractions import Fraction


def rank(rows):
    """Independent rational row elimination; does not reuse Lean's logic."""
    a = [list(map(Fraction, row)) for row in rows]
    i = 0
    for j in range(4):
        pivot = next((k for k in range(i, len(a)) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        for k in range(i + 1, len(a)):
            w = a[k][j] / a[i][j]
            for c in range(j, 4):
                a[k][c] -= w * a[i][c]
        i += 1
    return i


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def combine(vectors, coeff):
    return tuple(map(sum, zip(*(tuple(c*x for x in v) for c, v in zip(coeff, vectors, strict=True)), strict=True)))


def unit(i):
    return tuple(int(i == j) for j in range(4))


def check(order, active, raw, vec, weight, r):
    assert len(order) == r+1 and sorted(order) == sorted(active)
    assert rank([vec[k] for k in order]) == r
    # Every omission yields a basis for the circuit span.
    assert all(rank([vec[k] for k in order if k != a]) == r for a in order)
    assert all(weight[k] > 0 for k in order)
    assert combine([vec[k] for k in order], [weight[k] for k in order]) == (0,)*4
    assert all(dot(vec[k], vec[j]) <= 0 for k, j in itertools.combinations(order, 2))
    assert rank([vec[k] for k in raw]) == len(raw)
    assert all(dot(vec[k], vec[j]) == 0 for k in order for j in raw if j not in order)
    inside_raw = tuple(sorted(set(raw) & set(order)))
    assert len(inside_raw) == r-2
    anchor = 0 if r == 2 else inside_raw[0]
    axes_labels = [k for k in order if k != anchor]
    # Reindex from the arbitrary certificate order to the role order in Lean.
    target_roles = (list(inside_raw[1:]) if r == 4 else []) + [
        k for k in range(3) if k != anchor
    ]
    assert sorted(axes_labels) == sorted(target_roles)
    normalized = [Fraction(weight[k], weight[anchor]) for k in target_roles]
    assert combine([vec[k] for k in target_roles], normalized) == tuple(-v for v in vec[anchor])
    return tuple(normalized)


def main():
    result = []
    for d in (1, 2):
        raw = tuple(range(3, 3+d))
        for used in range(d+1):
            r = 2+used
            for inside in itertools.combinations(raw, used):
                active = (*range(3), *inside)
                outside = tuple(k for k in raw if k not in inside)
                for scale_rot in range(r+1):
                    # Test both equal and unequal primitive dependence coefficients.
                    scales = tuple(1 + ((i+scale_rot) % (r+1)) for i in range(r+1))
                    if scale_rot == 0:
                        scales = (1,) * (r+1)
                    height = math.lcm(*scales)
                    basis = [unit(i) for i in range(r)]
                    basis.append(tuple(-int(i < r) for i in range(4)))
                    vec = {k:tuple(scales[i]*v for v in basis[i]) for i,k in enumerate(active)}
                    vec.update({k:unit(r+i) for i,k in enumerate(outside)})
                    weight = {k:height//scales[i] for i,k in enumerate(active)}
                    normalized = {check(order, active, raw, vec, weight, r)
                                  for order in itertools.permutations(active)}
                    assert len(normalized) == 1
                    coeff = normalized.pop()
                    bad = dict(weight)
                    bad[active[-1]] += 1
                    try:
                        check(active, active, raw, vec, bad, r)
                    except AssertionError:
                        pass
                    else:
                        raise AssertionError("tampered circuit certificate accepted")
                    result.append({
                        "d":d, "rank":r, "active_raw":list(inside), "orders":math.factorial(r+1),
                        "scales":list(scales), "balanced_axes_coeff":[str(v) for v in coeff],
                    })
    assert {r["rank"] for r in result} == {2,3,4}
    return {"scope":"finite rational rank/label/normalization fixtures only",
            "fixtures":result,"order_checks":sum(r["orders"] for r in result)}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
