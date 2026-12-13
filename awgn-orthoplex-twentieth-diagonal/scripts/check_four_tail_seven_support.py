#!/usr/bin/env python3
"""Reproduce finite occupancy arithmetic for the degree-seven four-tail routes.

Only labelled support capacity and the stated cover-count implication are
checked. This does not check geometry, linear independence, the existence of
a circuit, or the conclusion of the AWGN theorem.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
import json


def census(histories, spares):
    labels = tuple(range(histories + spares))
    out = Counter((size - 1, sum(i < histories for i in support))
                  for size in range(2, len(labels) + 1)
                  for support in combinations(labels, size))
    expected = {}
    for rank, old in product(range(1, len(labels)), range(histories + 1)):
        new = rank + 1 - old
        if 0 <= new <= spares:
            expected[rank, old] = comb(histories, old) * comb(spares, new)
    if dict(out) != expected:
        raise AssertionError((histories, spares, out, expected))
    return out


initial = census(0, 7)
one_history = census(1, 5)
two_histories = census(2, 3)
three_histories = census(3, 1)
assert set(rank for rank, _ in initial) == set(range(1, 7))
assert sorted(old for rank, old in one_history if rank == 1) == [0, 1]
assert sorted(old for rank, old in two_histories if rank == 1) == [0, 1, 2]
assert sorted(old for rank, old in two_histories if rank == 2) == [0, 1, 2]
assert sorted(old for rank, old in two_histories if rank == 3) == [1, 2]
assert sorted(old for rank, old in two_histories if rank == 4) == [2]
assert sorted(old for rank, old in three_histories if rank == 1) == [1, 2]
assert sorted(old for rank, old in three_histories if rank == 2) == [2, 3]
assert sorted(old for rank, old in three_histories if rank == 3) == [3]

count = []
for total_covers in range(2, 5):
    # Abstract side conditions from the two counted reductions, not a
    # claim that every integer pair in this list is geometrically feasible.
    reachable = [(q, r) for q, r in product(range(4), range(2))
                 if q + 2 <= total_covers and r + 1 <= q]
    if total_covers <= 3:
        assert all(r == 0 for q, r in reachable)
    else:
        assert (2, 1) in reachable
    count.append(dict(total_covers=total_covers, residual_pairs=reachable))

def rows(data):
    return [[rank, old, multiplicity]
            for (rank, old), multiplicity in sorted(data.items())]

print(json.dumps(dict(
    scope="abstract labelled circuit support occupancy and integer count implications only",
    initial=rows(initial), one_history=rows(one_history),
    two_histories=rows(two_histories), three_histories=rows(three_histories),
    cover_count_implications=count), sort_keys=True))
