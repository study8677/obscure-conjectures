#!/usr/bin/env python3
"""Replay forbidden-pair incidences and the global arithmetic gap."""
from itertools import combinations, product
from math import comb

# Fix an ordinary pair. Two charged positive negative sets through it
# must have disjoint remaining pairs.
rest=list(combinations(range(2,10),2))
def maximum_disjoint(start,used):
    candidates=[i for i in range(start,len(rest)) if not (set(rest[i]) & used)]
    return max((1+maximum_disjoint(i+1,used|set(rest[i])) for i in candidates),default=0)
assert maximum_disjoint(0,set())==4
assert comb(4,2)==6 and comb(3,2)==3
assert 10*2*3==60 and 8+9*4==44

# A same-sign charged negative family is a matching on the ten sites.
max_b=10//2
assert max_b==5
maximum=-1
for a,b,h in product(range(comb(10,4)+1),range(max_b+1),range(2*comb(10,3)+1)):
    # Minimum U allowed by the two incidence inequalities.
    U=(max(3*a,3*h+2*b)+1)//2
    T=a+3*b+2*h-2*U
    assert T<=15
    maximum=max(maximum,T)
assert maximum==8 and 158<5*35
print(f"max_positive_half_pair_multiplicity=4; charged_negative_max={max_b}")
print(f"max_defect={maximum} global_coordinate_cap={150+maximum} minimum_required={5*35}")
