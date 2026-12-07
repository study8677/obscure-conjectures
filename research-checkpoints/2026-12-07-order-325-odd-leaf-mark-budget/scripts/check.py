#!/usr/bin/env python3
"""Exact checks for multiplicity, monotonicity, and the 6-by-70 contradiction."""
from fractions import Fraction
for v in range(18,81):
    norm=2-Fraction(4,v)
    assert 15-9*norm<0
a,b,m,M,N=6,70,84,39,241
D=max(0,(3*b-m+1)//2-a)
assert D==57 and D<=b-a
values=[a*M+(b-a)*V-2*m+D*max(0,9-V) for V in range(5,M+1)]
assert values==sorted(values) and values[0]==614>2*N
print(f"{D=} lower_unsigned={values[0]} max_unsigned={2*N}")
