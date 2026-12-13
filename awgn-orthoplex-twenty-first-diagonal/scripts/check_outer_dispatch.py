#!/usr/bin/env python3
"""Exact site-count profiles only; does not prove geometric realizability."""
from itertools import product

def profiles(gap):
    return {(d,e,b) for d,e,b in product(range(gap//2+1),range(gap+1),range(gap+1))
            if 2*d+e+b==gap}

assert len(profiles(20)) == 121
d21 = profiles(21)
assert len(d21) == 132
assert {(e,b) for d,e,b in d21 if d == 10} == {(1,0),(0,1)}
assert {21-b for d,e,b in d21 if d>=2 and b>0} == set(range(4,21))
assert {(d,e) for d,e,b in d21 if b==0} == {(d,21-2*d) for d in range(11)}
assert not any(2*11+e+b==21 for e,b in product(range(22),repeat=2))
print("PASS: 132 site-count profiles, two extremal codimension-ten profiles, deletion diagonals 4 through 20")
