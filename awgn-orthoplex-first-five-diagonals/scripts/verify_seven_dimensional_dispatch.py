#!/usr/bin/env python3
"""Finite exact checks for the 7D assembly, not a proof of any limit."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from verify_multiscale_physical_projection import dot, scale, add, unit

def reflect(z, x):
    return add(x,z,-2*dot(x,z)/dot(z,z))

def unit_frame(rng):
    A=[unit(i) for i in range(5)]
    for _ in range(7):
        z=[Q(rng.randrange(-3,4),rng.randrange(1,5)) for _ in range(7)]
        if dot(z,z):
            A=[reflect(z,x) for x in A]
    return A

def householder_replay():
    rng=Random(439173)
    for _ in range(60):
        A=unit_frame(rng)
        v=[Q(rng.randrange(-12,13),7) for _ in range(7)]
        w=[Q(rng.randrange(-12,13),11) for _ in range(7)]
        ref=dot(v,w)
        for j in range(5):
            if A[j]!=unit(j):
                delta=add(A[j],unit(j),-1)
                A=[reflect(delta,a) for a in A]
                v=reflect(delta,v)
                w=reflect(delta,w)
            assert A[:j+1]==[unit(i) for i in range(j+1)]
            assert dot(v,w)==ref
    print("PASS 60 exact five-axis frames and all 300 canonicalization stages")

def prefix_replay():
    for bits in product((False,True),repeat=5):
        p=sorted(range(5),key=lambda i:not bits[i])
        assert sorted(p)==list(range(5))
        assert [bits[i] for i in p]==[True]*sum(bits)+[False]*(5-sum(bits))
        doubled=p+[5+i for i in p]
        assert sorted(doubled)==list(range(10))
    print("PASS all 32 heavy masks and induced paired-site label permutations")

if __name__=='__main__':
    householder_replay()
    prefix_replay()
