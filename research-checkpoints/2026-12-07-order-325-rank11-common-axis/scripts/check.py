#!/usr/bin/env python3
"""Replay the polynomial dimension and rational frame bounds."""
from fractions import Fraction as F
from math import comb

n=12
Hmax=1+n+comb(n,2)
assert Hmax==79
for M,S,expected in [(35,30,5),(39,34,6)]:
    C=F(325,M)
    assert C-F(11,4)<F(49,4)
    D=lambda s:S+(M-S)*s*s/C
    gaps={str(s): M*s-D(s)-F(Hmax,4) for s in [F(3,2),F(5,2)]}
    assert all(x>0 for x in gaps.values())
    cap=(D(F(1,2))-F(M,2)-F(3,4))//2
    assert cap==expected
    print(f"{M=} excluded_axis_gaps={gaps} negative_integral_cap={cap}")

# For each possible number of negative marks and each ordinary mark
# of a positive-axis low, at least two negative-axis lows differ.
from itertools import combinations
cases=0
for B in range(4,12):
    for neg in combinations(range(11),B):
        for positive in range(11):
            assert sum(ordinary != positive for ordinary in neg)>=2
            cases+=1
print(f"opposite_axis_mark_cases={cases}")
