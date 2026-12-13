#!/usr/bin/env python3
"""Replay the necessary abstract support bounds for three histories and three raws."""
import json
from itertools import combinations

histories, raw, dimension = 3, 3, 4
labels = tuple((i < histories, i) for i in range(histories + raw))
patterns = set()
subsets = 0
for rank in range(1, dimension+1):
    for support in combinations(labels, rank+1):
        h = sum(is_history for is_history, _ in support)
        r = len(support) - h
        if not 1 <= h <= dimension + 1 - raw:
            continue
        if rank == dimension and r != raw:
            continue
        subsets += 1
        patterns.add((rank, h, r, raw-r, dimension-rank))
assert patterns == {(rank, h, rank+1-h, raw-rank-1+h, dimension-rank)
                    for h in (1, 2) for rank in range(1, h+3)}
print(json.dumps(dict(scope="label cardinalities only; not a check of geometric realizability",
                      subsets=subsets, patterns=sorted(patterns)), sort_keys=True))
