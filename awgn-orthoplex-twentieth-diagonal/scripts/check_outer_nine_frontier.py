#!/usr/bin/env python3
"""Independently enumerate the final codimension-nine integer profile frontier."""
from collections import Counter
from itertools import product
import json

def reasons(a,b,q):
    h=a+b+q
    rules={
        "three_tail_two_covers": a==3 and q==2 and 3<=b<=5,
        "two_tail_two_covers": a==2 and q==2 and 4<=b<=6,
        "four_tail_budget8": a==4 and q+b==8,
        "four_tail_budget7": a==4 and q+b==7,
        "four_tail_budget6": a==4 and q+b==6,
        "four_tail_budget5": a==4 and q+b==5,
        "five_tail_budget4plus": a==5 and q+b>=4,
        "height9_pure_four": (h,q,b)==(9,4,0),
        "height8_three_cover_guard": (h,q,b)==(8,3,1),
        "height8_two_cover_two_guard": (h,q,b)==(8,2,2),
        "height8_pure_three": (h,q,b)==(8,3,0),
        "height8_pure_four": (h,q,b)==(8,4,0),
        "height7_two_cover_two_guard": (h,q,b)==(7,2,2),
        "six_tail_small_raw": a==6 and b<=2 and q+b>=3,
        "seven_tail_small_raw": a==7 and b<=1 and q+b>=3,
        "eight_tail_pure": a==8 and b==0,
        "height7_pure_three": (h,q,b)==(7,3,0),
        "narrow_two_cover_one_guard": h<=8 and q==2 and b==1,
        "bare_two_covers": q==2 and b==0,
    }
    return {name for name,hit in rules.items() if hit}

base={(a,b,q) for a,b,q in product(range(9),repeat=3)
      if 2<=q<=a and a+b<9 and 8<=a+b+q}
via_height={(h-b-q,b,q) for h,q,b in product(range(8,17),range(2,9),range(9))
            if 2*q+b<=h and h-q<9}
assert base==via_height
survivors=sorted(t for t in base if not reasons(*t))
assert survivors==[(3,b,3) for b in range(2,6)]
assert all(a+b+q==2*q+b for a,b,q in survivors)
probe=(4,3,2)
assert probe in base and reasons(*probe)=={"four_tail_budget5"}
counts=Counter(r for t in base for r in reasons(*t))
print(json.dumps(dict(
    scope="finite implication conditional on 19 geometric exclusions, not a proof of the exclusions",
    base_profiles=len(base),rule_hits=dict(sorted(counts.items())),
    survivors=[dict(a=a,b=b,q=q,h=a+b+q) for a,b,q in survivors],
    omitted_exclusion_negative_control=dict(a=probe[0],b=probe[1],q=probe[2],rule="four_tail_budget5"),
),indent=2,sort_keys=True))
