#!/usr/bin/env python3
"""Replay cross-edge incidence bounds and sparse-cut arithmetic."""
from itertools import combinations_with_replacement
from math import comb

# A missing-cross graph is determined, up to permuting its eight columns,
# by its sorted list of eight four-bit column masks.
pop = [x.bit_count() for x in range(16)]
dense_cases = leaf_cases = max_t = max_leaf_t = 0
for cols in combinations_with_replacement(range(16), 8):
    M = sum(pop[x] for x in cols)
    if M > 12:
        continue
    degrees = [sum((x >> i) & 1 for x in cols) for i in range(4)]
    t = cols.count(15) * sum(d >= 4 for d in degrees)
    assert t <= 4 and (2*M+t)//4 <= 7
    dense_cases += 1
    max_t = max(max_t, t)
    if 7 in degrees:
        assert t <= 2 and (2*M+t)//4 <= 6
        leaf_cases += 1
        max_leaf_t = max(max_leaf_t, t)
assert max_t == 4 and max_leaf_t == 1
print(f"{dense_cases=} {max_t=} {leaf_cases=} {max_leaf_t=}")

sparse = {}
for q in range(12,19,2):
    k = (q-12)//2
    l = (28-q)//6
    sparse[q] = 2*comb(k,2)+l
assert sparse == {12:2, 14:2, 16:4, 18:7}
print(f"{sparse=}")
