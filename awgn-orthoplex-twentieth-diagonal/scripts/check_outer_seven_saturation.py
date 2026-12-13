#!/usr/bin/env python3
"""Check the finite saturation implication, not its geometric exclusions."""
from collections import Counter
from itertools import product
import json

listed = {
    7: {2:(1,2,3), 3:(0,1)},
    8: {2:(1,2,3,4), 3:(0,1,2), 4:(0,)},
    9: {3:(1,2,3), 4:(0,1)},
    10:{4:(1,2),5:(0,)},
}
excluded={(h,q,b) for h,covers in listed.items() for q,raw in covers.items() for b in raw}
assert len(excluded)==21
direct={(h,q,b) for h,q,b in product(range(7,11),range(2,6),range(8)) if 2*q+b<=h<=q+7}
by_rank=set()
for a,d,b in product(range(8),repeat=3):
    if a+d+b!=7: continue
    for q in range(2,a+1):
        h=a+b+q
        if 7<=h<=10:
            by_rank.add((h,q,b))
assert direct==by_rank
def keep(t,explicit):
    h,q,b=t
    return not ((h<=8 and q==2 and b==0) or (h==q+6 and b==0) or t in explicit)
survivors=sorted(t for t in direct if keep(t,excluded))
assert survivors==[(9,2,b) for b in range(6)]+[(10,3,b) for b in range(5)]
assert all(h==q+7 for h,q,b in survivors)
for h,q,b in survivors:
    a=h-q-b
    free=7-a-b
    assert a>=q and a+b==7 and free==0
probe=(7,2,2)
assert not keep(probe,excluded) and keep(probe,excluded-{probe}) and probe[0]<probe[1]+7
print(json.dumps(dict(
    scope="finite integer implication after the listed geometric exclusions; not a proof of those exclusions",
    base_profiles=len(direct),base_counts_by_height=sorted(Counter(h for h,_,_ in direct).items()),
    explicit_exclusion_profiles=sorted(excluded),survivors=survivors,
    removed_exclusion_negative_control=probe,
),indent=2,sort_keys=True))
