#!/usr/bin/env python3
"""Exact finite tests of reciprocal estimates on same-sign rational pairs."""
from fractions import Fraction as R
from itertools import product
from random import Random

def check_pair(a,b,c):
    assert c>0 and (a>=c and b>=c or a<=-c and b<=-c)
    eps=abs(a-b)/(c*c)
    assert (1/a-1/b)*a*b==b-a
    assert abs(1/a-1/b)<=eps

def main():
    rng=Random(46092026)
    n=0
    for s in (-1,1):
        for i,j,d in product(range(1,11),repeat=3):
            a,b=s*R(i,d),s*R(j,d)
            check_pair(a,b,min(abs(a),abs(b))); n+=1
    for _ in range(5000):
        a,b=[R(rng.randrange(1,1000),rng.randrange(1,1000)) for i in range(2)]
        s=rng.choice((-1,1))
        check_pair(s*a,s*b,min(a,b)/rng.randrange(1,9));n+=1
    rounds=0
    for target in range(2,40):
        lo,hi=R(1),R(target)
        for i in range(36):
            v=(lo+hi)/2
            if v*v<=target:lo=v
            else:hi=v
            assert lo*lo<=target<=hi*hi
            assert hi-lo==R(target-1,2**(i+1))
            check_pair(lo,hi,R(1))
            rounds+=1
    print(f"PASS {n} exact reciprocal pairs and {rounds} rational nested-bracket steps")
if __name__=='__main__':main()
