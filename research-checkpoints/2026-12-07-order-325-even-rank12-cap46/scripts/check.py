#!/usr/bin/env python3
"""Replay the finite support-count and triangle-budget arithmetic."""
from math import comb

high_edges = 8 * 4 // 2
low_neighbors = 36 - high_edges
high_high = 8 * comb(4, 2)
mixed = low_neighbors * (2 * 4)
required = (684 + high_edges) // 2 - high_high - mixed
bounds = {}
for double_count in range(13):
    for single_count in range(13 - double_count):
        if 2 * double_count + single_count != low_neighbors:
            continue
        b = (double_count + 2 * comb(double_count, 2)
             + double_count * single_count + comb(single_count, 2)
             + 4 * double_count)
        print(f"{double_count=} {single_count=} upper={b}")
        bounds[double_count] = b
assert bounds == {8: 134, 9: 136, 10: 140}
assert required == 142 > max(bounds.values())
print(f"{high_edges=} {low_neighbors=} {high_high=} {mixed=} {required=}")
