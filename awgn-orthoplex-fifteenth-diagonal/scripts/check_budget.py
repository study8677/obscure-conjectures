#!/usr/bin/env python3
"""Integer site budgets for gap fifteen; not a geometric feasibility test."""
from itertools import product

gap = 15
rows = [(d, e, b) for d, e, b in product(range(8), range(16), range(16))
        if 2*d + e + b == gap]
assert len(rows) == 72
assert [(e, b) for d, e, b in rows if d == 7] == [(0, 1), (1, 0)]
for d, e, b in rows:
    if d >= 2 and b > 0:
        assert 4 <= gap-b <= 14

def compositions(n):
    return [()] if n == 0 else [(a,)+tail for a in range(1,n+1)
                                 for tail in compositions(n-a)]
for d, excess, size in [(5, 5, 16), (6, 3, 4), (7, 1, 1)]:
    assert (d, excess, 0) in rows
    assert len(compositions(excess)) == size
    profiles = sorted({tuple(sorted(c)) for c in compositions(excess)})
    print(f"rank {d}: all-singular excess {excess}, {len(profiles)} partitions, {size} compositions")
print("PASS: 72 arithmetic budgets; regular-site deletion for d>=2 leaves a gap in 4..14")
