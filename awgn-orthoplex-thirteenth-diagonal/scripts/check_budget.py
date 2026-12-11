#!/usr/bin/env python3
"""Exact enumeration of the arithmetic budgets, not of geometric cases."""
from itertools import product

rows = [(d,e,r) for d,e,r in product(range(7),range(14),range(14))
        if 2*d+e+r == 13]
assert len(rows) == 56
assert [t for t in rows if t[0] == 6] == [(6,0,1),(6,1,0)]
allocations = {tuple(x) for n in range(1,4)
               for x in product(range(1,4),repeat=n) if sum(x) == 3}
assert allocations == {(3,), (1,2), (2,1), (1,1,1)}
print('PASS: 56 site budgets, 2 at rank 6, 4 ordered positive excess allocations at rank 5')
