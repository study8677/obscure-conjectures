#!/usr/bin/env python3
"""Replay the perfect-matching obstruction and integer bounds."""
from itertools import combinations
from math import comb

J=set(range(4))
matchings={frozenset((frozenset(x),frozenset(J-set(x)))) for x in combinations(J,2)}
assert len(matchings)==3
pairs=list(map(frozenset,combinations(range(4,12),2)))
n=0
for a,b in combinations(pairs,2):
    for matchup in matchings:
        overlaps={len((i | a) & (j | b)) for i in matchup for j in matchup}
        assert overlaps - {1,2}
        n+=1
assert n==1134
assert 28+len(matchings)+4<36
print(f"matchings={len(matchings)} incompatible_same_matching_pairs={n}")

poss={}
for l in range(1,5):
    cases=[]
    for d in range(4):
        for f in range(9):
            if d+l<4 or d>comb(f,2):
                continue
            for q in range(0,29,2):
                if q+6*l>28 or q+7*l+(4-l)*f>32:
                    continue
                for e in range(0,29,2):
                    if e+d<=28:
                        cases.append((e+q,l,d,f,q,e))
    high=max(x[0] for x in cases)
    poss[l]=high
    for x in cases:
        if x[0]>=40:
            assert x==(40,1,3,3,16,24)
            # The cross-degree-four site is outside the doubled slots.
            # Only one missing positive edge remains.
            assert 4+7-(28-x[-1]-x[2])>9
assert poss=={1:40,2:38,3:34,4:32}
print(f"pre_degree_check_caps={poss}; final=38")
