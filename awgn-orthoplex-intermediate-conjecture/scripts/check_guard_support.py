#!/usr/bin/env python3
"""Finite rational replay of support/sign conditions, not geometric proof."""
import itertools
import json
from fractions import Fraction as Q


def require(ok):
    if not ok:
        raise ValueError("finite guard support check failed")


def weighted(xs):
    return sum((w * x for w, x in xs), Q(0))


point_types = list(itertools.product([Q(1, 3), Q(1), Q(7, 3)],
                                    [Q(0), Q(-1, 5), Q(-1), Q(-3)]))
lists_checked = polar_holds = 0
for n in range(5):
    for pts in itertools.product(point_types, repeat=n):
        v = weighted(pts)
        require(v <= 0)
        if v >= 0:
            require(all(x == 0 for w, x in pts))
            polar_holds += 1
        lists_checked += 1

choices = [Q(i, 2) for i in range(-4, 5)]
nonacute = orthogonal = 0
for r, f in itertools.product(choices, repeat=2):
    if 0 <= r and r + f <= 0:
        require(f <= 0)
        nonacute += 1
        if f == 0:
            require(r == 0)
            orthogonal += 1

supports_checked = 0
for entries in itertools.product([Q(0), Q(-1, 7), Q(-1, 4)], repeat=3):
    x, y, z = entries
    gram = [[1,x,y],[x,1,z],[y,z,1]]
    require(all(1 > sum(abs(gram[i][j]) for j in range(3) if j != i)
                for i in range(3)))
    for a in itertools.product(range(3), repeat=3):
        if min(sum(gram[i][j] * a[j] for j in range(3)) for i in range(3)) < 0:
            continue
        used = [i for i in range(3) if a[i] > 0]
        excluded = [i for i in range(3) if a[i] == 0]
        require(all(gram[i][j] == 0 for i in used for j in excluded))
        supports_checked += 1

require(weighted([(Q(0), Q(-1))]) == 0)
require(weighted([(Q(1), Q(-1)), (Q(1), Q(1))]) == 0)
print(json.dumps(dict(
    finite_weighted_lists=lists_checked, polar_premise_cases=polar_holds,
    mixed_nonacute_cases=nonacute, orthogonal_free_cases=orthogonal,
    sampled_block_gram_support_cases=supports_checked,
    negative_controls=["zero weight can hide a negative score",
                       "positive dot can cancel negative dot"],
    scope="rational finite tests only; geometric move existence and AWGN limit not checked"), sort_keys=True, indent=2))
