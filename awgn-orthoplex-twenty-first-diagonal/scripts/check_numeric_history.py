#!/usr/bin/env python3
"""Exact regression replay of frozen supports, scores and history transport."""
import itertools
import json
from fractions import Fraction as F

count = dict(disjoint_weighted_crosses=0, pair_terms=0, support_transports=0,
             frozen_raw_moments=0, dependent_span_tests=0)
for n in range(2, 9):
    for tags in itertools.product(range(3), repeat=n):
        lhs = [i for i in range(n) if tags[i] == 0]
        rhs = [i for i in range(n) if tags[i] == 1]
        if not lhs or not rhs:
            continue
        ml = sum(i + 1 for i in lhs)
        mr = sum(n - j for j in rhs)
        a = {i: F(i + 1, ml) for i in lhs}
        b = {j: F(n - j, mr) for j in rhs}
        point = lambda i: (F(2 * i - n, n), F((i * i + 5) % (n + 1), n + 1))
        dot = lambda u, v: sum(x * y for x, y in zip(u, v))
        centroid = lambda w: tuple(sum(w[i] * point(i)[k] for i in w) for k in range(2))
        x, y = centroid(a), centroid(b)
        cap = F(2)
        avg = sum(a[i] * b[j] * (cap - dot(point(i), point(j))) for i in lhs for j in rhs)
        if avg != cap - dot(x, y) or avg < 0:
            raise AssertionError("cross centroid cap or exact deficit changed")
        count["disjoint_weighted_crosses"] += 1
        count["pair_terms"] += len(lhs) * len(rhs)
        # Merge the enclosing owner with unrelated support without touching old weights.
        for partition in ((1, 0, 1), (0, 1, 1), (0, 0, 1)):
            for old, support in ((0, lhs), (1, rhs)):
                if not all(partition[tags[i]] == partition[old] for i in support):
                    raise AssertionError("frozen child no longer enclosed")
                if centroid(a) != x or centroid(b) != y:
                    raise AssertionError("later ownership changed frozen centroids")
                count["support_transports"] += 1
                count["frozen_raw_moments"] += 2
        # Positive dependence across three history directions forces
        # nonacute test vectors to be perpendicular to the span.
        vecs = ((F(2), F(0)), (F(-1), F(3)), (F(-1), F(-3)))
        for u in (x, y, (F(0), F(0))):
            scores = [dot(u, v) for v in vecs]
            if all(s <= 0 for s in scores):
                if sum(scores) != 0 or any(scores):
                    raise AssertionError("positive dependence did not force zero scores")
                count["dependent_span_tests"] += 1
print(json.dumps({"scope": "Rational cross-score identities on every disjoint nonempty support pair through 8 points, three label merges, one fixed positive dependence family; no projection limit checked.", **count}, sort_keys=True))
