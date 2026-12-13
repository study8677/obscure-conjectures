#!/usr/bin/env python3
"""Independently replay finite D21 activation count states, not geometry."""
from functools import cache
from itertools import product
import json


def check(ok):
    if not ok:
        raise ValueError("activation count invariant failed")


def moves(s):
    c, g, e, live = s
    for a in range(1, g + 1):
        yield (c + a, g - a, e, live), (0, 0, a)
    for fresh, rank in product(range(e + 1), repeat=2):
        used = fresh + rank
        if 0 < used <= min(e, live):
            for absorb in range(g + 1):
                yield (c + absorb + rank, g - absorb + fresh,
                       e - used, live - used), (fresh, rank, absorb)


def potential(s):
    return 2 * s[2] + s[1]


counts = {}
for d in range(11):
    cases = edges = best = 0
    for k in (3, 4, 11):
        @cache
        def longest(s):
            c, g, e, live = s
            check(c + g + e == d and live == k + e)
            nonlocal_future = []
            for t, (fresh, rank, absorb) in moves(s):
                check(potential(s) - potential(t) == fresh + 2 * rank + absorb > 0)
                check(min(t) >= 0 and t[3] - t[2] == k)
                nonlocal_future.append(1 + longest(t))
            return max(nonlocal_future, default=0)

        for c in range(d + 1):
            for g in range(d - c + 1):
                e = d - c - g
                s = (c, g, e, k + e)
                depth = longest(s)
                # The abstract ledger alone admits one-at-a-time promotion
                # then one-at-a-time absorption. Geometry need not attain it.
                check(depth == potential(s))
                edges += sum(1 for _ in moves(s))
                cases += 1
                best = max(best, depth)
    counts[d] = dict(states=cases, transition_instances=edges, max_steps=best)
check(counts[10]["max_steps"] == 20)
base = (0, 0, 3, 6)
corrupted = (0, 1, 2, 6)    # forgot to remove the label promoted to guard
check(sum(corrupted[:3]) == sum(base[:3]) and corrupted[3] - corrupted[2] != base[3]-base[2])
print(json.dumps({
    "dimensions": counts,
    "k_samples": [3, 4, 11],
    "negative_control": "promotion without dropping a live label",
    "scope": "integer schedules and exact potential bounds only; no geometric moves or AWGN limit are verified"
}, sort_keys=True, indent=2))
