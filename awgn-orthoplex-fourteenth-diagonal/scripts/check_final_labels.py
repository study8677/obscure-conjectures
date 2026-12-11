#!/usr/bin/env python3
"""Arithmetic audit of the final multisimplex transition."""
from itertools import product
excluded = {
    (7, 2, 1), (7, 2, 2), (7, 2, 3), (7, 3, 0), (7, 3, 1),
    (8, 2, 1), (8, 2, 2), (8, 2, 3), (8, 2, 4), (8, 3, 0),
    (8, 3, 1), (8, 3, 2), (8, 4, 0),
    (9, 3, 1), (9, 3, 2), (9, 3, 3), (9, 4, 0), (9, 4, 1),
    (10, 4, 1), (10, 4, 2), (10, 5, 0),
}
remaining = []
for h, q, b in product(range(7, 11), range(2, 6), range(8)):
    if 2*q+b > h or h > q+7:
        continue
    if (h <= 8 and q == 2 and b == 0) or (h == q+6 and b == 0):
        continue
    if (h, q, b) not in excluded:
        remaining.append((h, q, b))
assert remaining and all(h == q+7 for h, q, _ in remaining)
print(f"PASS: {len(remaining)} closing height/group/guard triples; all satisfy h=q+7")
