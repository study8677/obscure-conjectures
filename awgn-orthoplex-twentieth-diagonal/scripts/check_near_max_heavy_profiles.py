#!/usr/bin/env python3
"""Exhaustive integer component signatures near the heavy rank ceiling."""
from collections import Counter
from itertools import product
from fractions import Fraction as F
import json


def require(ok, *details):
    if not ok:
        raise ValueError(details)


def partitions(n, at_least=1):
    if n == 0:
        yield ()
    else:
        for x in range(at_least, n+1):
            for tail in partitions(n-x, x):
                yield (x,)+tail


def expected(d, h):
    if h == 2*d:
        return {(d, (2,)*d, ())}
    if h == 2*d-1:
        return {(d, (2,)*(d-1), (1,)), (d, (2,)*(d-2)+(3,), ())}
    z = d-2
    rows = {(d-1, (2,)*(d-1), ()), (d, (2,)*z, (1,1)),
            (d, (2,)*z, (2,))}
    if z >= 1:
        rows.update({(d, (2,)*(z-1)+(3,), (1,)),
                     (d, (2,)*(z-1)+(4,), ())})
    if z >= 2:
        rows.add((d, (2,)*(z-2)+(3,3), ()))
    return rows


counts = {}
enumerated_colorings = 0
for d in range(2, 11):
    for h in (2*d-2, 2*d-1, 2*d):
        exact = set()
        for profile in partitions(h):
            caps = sorted(Counter(profile).items())
            choices = [range(m+1) if s >= 2 else [0] for s, m in caps]
            for pick in product(*choices):
                enumerated_colorings += 1
                singular = tuple(x for (x,m), y in zip(caps,pick) for _ in range(y))
                regular = tuple(x for (x,m), y in zip(caps,pick) for _ in range(m-y))
                r = h-len(singular)
                if r <= d:
                    exact.add((r,singular,regular))
        require(exact == expected(d,h), d, h, sorted(exact), sorted(expected(d,h)))
        counts[f"{d}:{h}"] = len(exact)

# A connected regular pair can legitimately use both regular slots:
# off-diagonal entry -1/3, determinant 8/9 and full rank 2.
G = ((F(1), F(-1,3)), (F(-1,3), F(1)))
det = G[0][0]*G[1][1]-G[0][1]*G[1][0]
require(G[0][0] > 0 and G[0][1] < 0 and det == F(8,9)
        and (4,(2,2),(2,)) in expected(4,6))
print(json.dumps({"dimensions": [2,10], "heavy_counts_relative_to_ceiling": [-2,-1,0],
                  "accepted_signature_counts": counts,
                  "examined_tagged_partitions": enumerated_colorings,
                  "negative_control": "cannot_split_every_regular_pair_into_orthogonal_singletons",
                  "scope": "Integer Gram-component profiles only, not geometric realizability."},
                 indent=2, sort_keys=True))
