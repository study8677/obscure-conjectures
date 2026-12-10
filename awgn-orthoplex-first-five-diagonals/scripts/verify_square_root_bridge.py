#!/usr/bin/env python3
"""Finite, exact replay of the square-root bracket recurrence."""
from fractions import Fraction as Q
from itertools import product

def run():
    values = {Q(a,b) for a,b in product(range(37),range(1,23))}
    values |= {Q(1,2**n) for n in range(1,42)}
    values |= {Q(2**n-1) for n in range(1,37)}
    values |= {Q(a,b)**2 for a,b in product(range(13),range(1,8))}
    for s in sorted(values):
        lo,hi=Q(0),s+1
        for _ in range(48):
            mid=(lo+hi)/2
            l,h=(mid,hi) if mid*mid<=s else (lo,mid)
            assert 0<=lo<=l<=h<=hi
            assert l*l<=s<=h*h
            assert h-l==(hi-lo)/2
            lo,hi=l,h
        assert hi-lo==(s+1)/2**48
    print(f"PASS {len(values)} exact rational radicands, {len(values)*48} bracket steps")

if __name__=='__main__':
    run()
