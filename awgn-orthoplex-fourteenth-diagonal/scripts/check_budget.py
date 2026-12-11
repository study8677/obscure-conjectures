#!/usr/bin/env python3
"""Exact integer site budgets; does not certify geometric realizability."""
from itertools import product

rows = [(d, e, b) for d, e, b in product(range(8), range(15), range(15))
        if 2*d+e+b == 14]
assert len(rows) == 64
assert [t for t in rows if t[0] == 7] == [(7, 0, 0)]
assert [e for d, e, b in rows if d == 6 and b == 0] == [2]
print("PASS: 64 site budgets, one all-pair rank-seven budget")
