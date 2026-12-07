#!/usr/bin/env python3
"""Replay complement shapes, residual constraints, and triangle budgets."""
from itertools import combinations
from fractions import Fraction
from math import comb
edges=set(combinations(range(9),2))
C4={tuple(sorted((i,(i+1)%4))) for i in range(4)}
def pos_counts(J,base):
    B=[e for e in base if not set(e)&set(J)]
    D=[sum(i in e for e in B) for i in range(9)]
    return len(B),sum(comb(d,2) for d in D)
assert pos_counts([],edges)==(36,252)
assert pos_counts([0],edges)==(28,168)
base=edges-C4
assert pos_counts([],base)==(32,200)
assert pos_counts([4],base)==(24,124)
assert pos_counts([0],base)==(26,145)
assert pos_counts([0,1],base)==(20,95)
assert Fraction(325,39)-Fraction(9,4)<Fraction(27,4)
for L,B in [(32,488),(36,684)]:
    N=L-28
    assert 168+3*21+(N-3)*7+comb(N,2)<(B+28)//2
    N=L-32
    assert 200+32*N+comb(N,2)<(B+32)//2
    N=L-24
    bound=136 if L==36 else max(4*14+4*10,19+3*14+4*10,2*19+4*10+2*7)
    assert 124+bound+comb(N,2)<(B+24)//2
    N=L-26
    bound=108 if L==36 else 94
    assert 145+bound+comb(N,2)<(B+26)//2
    N=L-20
    coarse=95+30+10+(N-3)*6+comb(N,2)
    bound=coarse if L==36 else coarse-2
    assert bound<(B+20)//2
    print(f"{L=} complete_cap_violated=True four_cycle_pair_negative_upper={bound}")
