#!/usr/bin/env python3
"""Exact rational checks for the unrestricted-gap orthoplex upper construction."""
from fractions import Fraction as Q
from itertools import combinations


def dot(a, b):
    return sum(val * b.get(i, 0) for i, val in a.items())


def make(k, g, h):
    u = -2*h
    P = g*h*h
    F = (g-1)*h*h
    v = [{i: sign*(1-P)/(1+P), **{j: u/(1+P) for j in range(k,k+g)}}
         for i in range(k) for sign in (1, -1)]
    v.extend({j: (1-F)/(1+F) if j == i else u/(1+F) for j in range(k,k+g)}
             for i in range(k,k+g))
    return v


def verify():
    configs = 0
    pairs = 0
    for k in (3, 4, 7, 13):
        for gap in (1, 2, 3, 4, 5, 7, 8, 9, 12, 24, 48, 72):
            for b in (max(8,16*gap), max(8,16*gap)+1,
                      5*max(8,16*gap)):
                a = Q(1,b*b)
                assert 0 < a <= Q(1,64) and gap*a <= Q(1,16)
                v = make(k,gap,a)
                assert all(dot(x,x)==1 for x in v)
                all_scores = [(i,j,dot(v[i],v[j])) for i,j in combinations(range(len(v)),2)]
                for t in (Q(b**3), Q(b**3+(b+1)**3,2), Q((b+1)**3)-Q(1,b+1)):
                    assert b**3<=t<(b+1)**3 and t*a>=b and (t*4*gap*a*a)*b <= 32*gap
                    kept=0
                    for i,j,score in all_scores:
                        if j<2*k and i//2!=j//2:
                            assert 0<=score<=4*gap*a*a
                            kept+=1
                        else:
                            assert score<=-a/2 and t*score<=-Q(b,2)
                    assert 2*kept==4*k*(k-1)
                    configs += 1
                    pairs += len(all_scores)
    print(f"PASS {configs} exact configurations and {pairs} pair bounds, gaps through 72")


if __name__ == "__main__":
    verify()
