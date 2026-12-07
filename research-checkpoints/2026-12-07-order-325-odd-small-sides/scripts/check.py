#!/usr/bin/env python3
"""Replay degree sums and all triple incidence patterns."""
from itertools import combinations, combinations_with_replacement
def odd_floor(x):
    return x if x%2 else x-1
candidates=[]
for m in range(80,91,2):
    for k in (5,6,7):
        for l in (5,6,7):
            if m<=63+2*k+odd_floor(10-l) and m<=63+2*l+odd_floor(10-k):
                candidates.append((m,k,l))
assert candidates==[(80,7,7)]
assert 9*7+7*2+1==78
print(f"near_complete_arithmetic_candidates={candidates}; exceptional_pair_isolated=True")
for k in range(2,5):
    triples=list(map(set,combinations(range(4),3)))
    large=set(range(k))
    def compatible(a,b):
        return len(a&b)<2 or not (a&b&large)
    maxima=0
    for j in (1,2,3):
        for xs in combinations_with_replacement(triples,j):
            if all(compatible(a,b) for a,b in combinations(xs,2)):
                maxima=max(maxima,j)
    assert maxima==(2 if k==2 else 1)
    print(f"{k=} maximum_triples={maxima}")
