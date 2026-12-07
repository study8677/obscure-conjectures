#!/usr/bin/env python3
"""Replay all norm, incidence, and triangle-gap arithmetic."""
from math import comb
from fractions import Fraction
assert 3*9+6*7==69
projection=lambda n: Fraction(n)-Fraction(n*n,18)
assert all(projection(k)>3 for k in range(4,15))
assert projection(3)==Fraction(5,2)
for H,B in [(33,678),(37,902)]:
    highN=16
    lowN=H-highN
    upper=2*comb(8,2)+9*lowN+comb(lowN,2)
    required=(B+highN)//2
    assert upper<required
    print(f"{H=} triangle_upper={upper} {required=}")
