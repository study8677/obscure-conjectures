#!/usr/bin/env python3
"""Finite integer verification of the planar heavy-direction classification."""
from collections import Counter
from itertools import combinations
from math import gcd
import json


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1]


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def require(condition, *data):
    if not condition:
        raise ValueError(data)


def components(vectors):
    remaining = set(range(len(vectors)))
    groups = []
    while remaining:
        seed = min(remaining)
        remaining.remove(seed)
        group = [seed]
        for i in group:
            new = {j for j in remaining if dot(vectors[i], vectors[j]) < 0}
            group.extend(sorted(new))
            remaining.difference_update(new)
        groups.append(tuple(vectors[i] for i in group))
    return groups


def neg(p):
    return -p[0], -p[1]


vectors = [p for x in range(-3, 4) for y in range(-3, 4)
           if gcd(x, y) == 1 for p in [(x, y)]]
shape = Counter()
tested = Counter()
for size in (2, 3, 4, 5):
    for choices in combinations(vectors, size):
        tested[str(size)] += 1
        if any(dot(p, q) > 0 for p, q in combinations(choices, 2)):
            continue
        groups = components(choices)
        if size == 2:
            p, q = choices
            require(det(p, q) != 0 or p == neg(q), choices)
            shape["two_independent" if det(p, q) else "two_opposite"] += 1
        elif size == 3 and len(groups) == 1:
            p, q, r = choices
            # This explicit coefficient vector is perpendicular to each row.
            # Testing one sign, or its negative, verifies positive dependence.
            a, b, c = det(q, r), det(r, p), det(p, q)
            require((a > 0 and b > 0 and c > 0) or (a < 0 and b < 0 and c < 0), choices)
            require(all(a * p[i] + b * q[i] + c * r[i] == 0 for i in range(2)), choices)
            shape["three_positive_triangle"] += 1
        else:
            expected = [1, 2] if size == 3 else [2, 2]
            require(size in (3, 4) and sorted(map(len, groups)) == expected, choices)
            require(all(g[0] == neg(g[1]) for g in groups if len(g) == 2), choices)
            require(all(dot(p, q) == 0 for p in groups[0] for q in groups[1]), choices)
            shape["three_opposite_and_orthogonal" if size == 3 else "four_two_orthogonal_pairs"] += 1

# The orthogonal singleton is not expressible in a strictly positive relation
# with the two opposite horizontal vectors; it must have its own case.
bad_if_forced_to_triangle = ((1, 0), (-1, 0), (0, 1))
require(len(components(bad_if_forced_to_triangle)) == 2)
# Compare with five directions once the pairwise cap is relaxed.
cap_violations = ((1, 0), (0, 1), (-1, 0), (0, -1), (1, 1))
# A fifth 45-degree ray produces two positive dots, not just one; count them.
# This is a negative control for dropping either/both of those cap checks.
require(sum(dot(p, q) > 0 for p, q in combinations(cap_violations, 2)) == 2)
print(json.dumps({"primitive_vector_count": len(vectors), "coordinate_bound": 3,
                  "examined_sets_by_size": dict(tested), "accepted_shapes": dict(shape),
                  "negative_controls": ["orthogonal_singleton_is_not_positive_triangle",
                                        "fifth_ray_requires_two_cap_violations_in_fixture"]},
                 indent=2, sort_keys=True))
