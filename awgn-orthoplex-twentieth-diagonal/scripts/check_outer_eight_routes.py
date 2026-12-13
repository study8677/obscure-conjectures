#!/usr/bin/env python3
"""Finite low-height exclusions and sole high profile for codimension eight."""
from collections import Counter
from itertools import product
import json

def tuples(lo,hi,tight=False):
    by_shape={(a,b,q,a+b+q) for a,b,q in product(range(hi+1),repeat=3)
              if 2<=q<=a and lo<=a+b+q<=hi and (not tight or a+b<8)}
    by_height={(h-b-q,b,q,h) for h,q,b in product(range(lo,hi+1),range(2,hi+1),range(hi+1))
               if 2*q+b<=h and (not tight or h-q<8)}
    assert by_shape==by_height
    return by_shape

explicit_low={7:{2:(2,3),3:(0,1)},8:{2:(2,3,4),3:(0,1,2),4:(0,)},
              9:{2:(1,2,3,4,5),3:(0,1,2,3),4:(0,1)}}
stated={(h,q,b) for h,rows in explicit_low.items() for q,rs in rows.items() for b in rs}
assert len(stated)==22
low=tuples(7,9)
actual_low={(h,q,b) for _,b,q,h in low}
easy={(h,2,0) for h in range(7,10)}
narrow={(h,2,1) for h in range(7,9)}
assert not (stated&easy or stated&narrow) and actual_low==stated|easy|narrow
low_probe=(8,3,2)
assert low_probe in stated and low_probe not in easy|narrow
assert actual_low-(stated-{low_probe})-easy-narrow=={low_probe}

def high_reasons(a,b,q,h):
    return {name for name,condition in {
        "bare_two_covers":q==2 and b==0,
        "pure_seven":a==7 and b==0,
        "ten_pure_four":(h,q,b)==(10,4,0),
        "ten_pure_five":(h,q,b)==(10,5,0),
        "ten_three_cover_one_raw":(h,a,q,b)==(10,6,3,1),
        "ten_five_compact":h==10 and q+b==5 and a==5 and q in (3,4),
        "ten_six_compact":(h,a,q,b)==(10,4,4,2),
        "ten_three_cover_four_raw":(h,a,q,b)==(10,3,3,4),
        "ten_three_cover_three_raw":(h,a,q,b)==(10,4,3,3),
        "high_five_tail":h>=11 and a==5,
        "high_six_tail":h>=11 and a==6,
    }.items() if condition}

high=tuples(10,12,tight=True)
surv=sorted(x for x in high if not high_reasons(*x))
assert surv==[(4,3,4,11)]
assert all(q+b-4==h-8 for a,b,q,h in surv)
probe=(4,2,4,10)
assert probe in high and high_reasons(*probe)=={"ten_six_compact"}
hits=Counter(rule for t in high for rule in high_reasons(*t))
print(json.dumps({
    "scope":"conditional integer routing only; does not verify excluded geometries or the final witness",
    "low_profiles":len(low),"low_counts_by_height":sorted(Counter(x[3] for x in low).items()),
    "low_explicit_exclusion_count":len(stated),"low_negative_control_hqb":low_probe,
    "high_profiles":len(high),"high_reason_hits":dict(sorted(hits.items())),
    "high_survivors_habq":[(h,a,b,q) for a,b,q,h in surv],
    "high_negative_control_habq":(probe[3],probe[0],probe[1],probe[2]),
},indent=2,sort_keys=True))
