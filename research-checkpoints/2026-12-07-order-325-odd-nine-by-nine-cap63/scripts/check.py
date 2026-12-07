#!/usr/bin/env python3
"""Replay the signed and unsigned gauge norm screens and triangle gaps."""
from math import comb
from fractions import Fraction
assert all(Fraction(k)-Fraction(k*k,18)>3 for k in range(4,15))
assert all(Fraction(k)-Fraction(64,18)>3 for k in (15,16))
for n in range(19):
    if Fraction(n)-Fraction(n*n,18)<=3:
        assert min(n,18-n)<=3
for high,B in [(33,678),(37,902)]:
    N=high-16
    up=2*comb(8,2)+9*N+comb(N,2)
    req=(B+16)//2
    assert up<req
    print(f"{high=} upper={up} required={req}")
assert 9*7==63
