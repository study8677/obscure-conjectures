#!/usr/bin/env python3
"""Finite regression of the planar selector for bounded scaled centroids."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json
from math import comb


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(p, q):
    return p[0] * q[1] - p[1] * q[0]


def require(check, *info):
    if not check:
        raise ValueError(info)


def plan(p, labels, counters):
    n = len(labels)
    if n <= 3:
        counters["base"] += 1
        return []
    normals = [(1, 0)]
    for i in labels:
        x, y = p[i]
        if (x, y) != (0, 0):
            normals.extend(((-y, x), (y, -x)))
    for a, b in normals:
        if not all(dot((a, b), p[i]) >= 0 for i in labels):
            continue
        counters["half_plane"] += 1
        ordinates = {i: dot((-b, a), p[i]) for i in labels}
        pos = [i for i in labels if ordinates[i] >= 0]
        neg = [i for i in labels if ordinates[i] < 0]
        if len(pos) == n or len(neg) == n:
            return list(combinations(labels[1:], 2))
        i = max(pos, key=ordinates.__getitem__)
        j = min(neg, key=ordinates.__getitem__)
        return list(combinations(pos, 2)) + list(combinations(neg, 2)) + [
            (r, s) for r in pos if r != i for s in neg if s != j]

    dep = next((([i], [1]) for i in labels if p[i] == (0, 0)), None)
    if dep is None:
        dep = next((([i, j], [dot(p[j], p[j]), -dot(p[i], p[j])])
                    for i, j in combinations(labels, 2)
                    if cross(p[i], p[j]) == 0 and dot(p[i], p[j]) < 0), None)
    if dep is None:
        for i, j, k in combinations(labels, 3):
            x, y, z = cross(p[j], p[k]), cross(p[k], p[i]), cross(p[i], p[j])
            if x > 0 and y > 0 and z > 0 or x < 0 and y < 0 and z < 0:
                dep = [i, j, k], [abs(x), abs(y), abs(z)]
                break
    require(dep is not None, p, labels)
    support, w = dep
    require(all(sum(a*p[i][j] for a, i in zip(w, support)) == 0 for j in range(2)), p, labels, dep)
    counters[f"support_{len(support)}"] += 1
    outside = [j for j in labels if j not in support]
    score = {i: sum(dot(p[i], p[j]) for j in outside) for i in support}
    i = max(support, key=score.__getitem__)
    require(score[i] >= 0, p, labels, support)
    return plan(p, [j for j in labels if j != i], counters) + [(i, j) for j in outside]


routes = Counter()
counts = Counter()
points = [(x, y) for x in range(-1, 2) for y in range(-1, 2)]
for n in range(3, 8):
    for bag in combinations_with_replacement(points, n):
        selected = [tuple(sorted(e)) for e in plan(bag, list(range(n)), routes)]
        target = comb(n - 2, 2)
        require(len(set(selected)) == len(selected) >= target, bag, selected)
        require(all(0 <= i < j < n for i, j in selected), bag, selected)
        require(sum(dot(bag[i], bag[j]) for i, j in selected) >= 0, bag, selected)
        # An independently calculated optimum at the exact cardinality,
        # rather than relying on the construction's selected set.
        all_scores = sorted((dot(a, b) for a, b in combinations(bag, 2)), reverse=True)
        require(sum(all_scores[:target]) >= 0, bag, all_scores)
        counts[str(n)] += 1

# Reject removing the same two vertices in all configurations.
bad_if_first_two_removed = ((0, 1), (0, -1), (1, 0), (-1, 0))
require(dot(*bad_if_first_two_removed[2:]) == -1)
require(len(plan(bad_if_first_two_removed, [0, 1, 2, 3], Counter())) >= 1)
print(json.dumps({"coordinate_box": [-1, 1], "cases_by_length": dict(counts),
                  "routes_including_recursive_calls": dict(routes),
                  "negative_controls": ["blindly_remove_first_two_vertices"]}, indent=2, sort_keys=True))
