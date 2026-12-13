#!/usr/bin/env python3
"""Independent integer census; not a certificate of the geometric branches."""
from itertools import product, combinations_with_replacement
from collections import Counter
import json

gap, z = 20, 10
outer=[(d,e,b) for d,e,b in product(range(gap+1),repeat=3) if 2*d+e+b==gap]
assert len(outer)==121
assert [(e,b) for d,e,b in outer if d==10]==[(0,0)]
assert [(e,b) for d,e,b in outer if d==9]==[(0,2),(1,1),(2,0)]
assert {gap-b for d,e,b in outer if d>=2 and b>0}==set(range(4,20))
row={(a+b+q,a,b,q) for a,b,q in product(range(z), repeat=3) if a+b<z and 2<=q<=a}
partition_view=set()
for q in range(2,z):
    for tails in combinations_with_replacement(range(1,z),q):
        a=sum(tails)
        if a>=z:continue
        for b in range(z-a):
            partition_view.add((sum(k+1 for k in tails)+b,a,b,q))
assert row==partition_view and len(row)==120
high_shapes=[(18,9,0,9),(17,8,1,8),(17,9,0,8)]
assert {x for x in row if x[0]>=17}==set(high_shapes)
fns={
    "highest_layers": lambda h,a,b,q:h>=17,
    "nine_tail": lambda h,a,b,q:a==9 and b==0,
    "eight_tail": lambda h,a,b,q:a==8 and b<=1 and q+b>=3,
    "seven_tail": lambda h,a,b,q:a==7 and b<=2 and q+b>=4,
    "six_tail": lambda h,a,b,q:a==6 and q+b>=6,
}
union=set(); sizes={}
for name,pred in fns.items():
    s={x for x in row if pred(*x)}
    union|=s
    sizes[name]=dict(individual=len(s),union=len(union))
assert [v["union"] for v in sizes.values()]==[3,9,21,36,46]
assert sorted(x for x in row-union if x[0]>=14)==[(14,5,4,5)]
assert sorted(x for x in row-union if x[0]==13)==[(13,4,5,4),(13,5,3,5),(13,5,4,4)]
extra={
    "two_free": lambda h,a,b,q:q==2 and b==0,
    "one_small_guard": lambda h,a,b,q:h<=8 and q==2 and b==1,
    "wider_seven_tail": lambda h,a,b,q:a==7 and b<=2 and q+b>=3,
    "wider_six_tail": lambda h,a,b,q:a==6 and q+b>=4,
    "five_tail_at_eight": lambda h,a,b,q:a==5 and q+b==8,
    "five_tail_at_nine": lambda h,a,b,q:a==5 and q+b==9,
    "four_tail_height_thirteen": lambda h,a,b,q:(h,a,b,q)==(13,4,5,4),
    "five_tail_at_seven": lambda h,a,b,q:a==5 and q+b==7,
    "five_tail_at_six": lambda h,a,b,q:a==5 and q+b==6,
    "five_tail_at_five": lambda h,a,b,q:a==5 and q+b==5,
    "four_tail_height_twelve_three_covers": lambda h,a,b,q:(h,a,b,q)==(12,4,5,3),
    "five_tail_at_four": lambda h,a,b,q:a==5 and q+b==4,
    "five_tail_at_most_three": lambda h,a,b,q:a==5 and q+b<=3,
    "six_tail_at_most_three": lambda h,a,b,q:a==6 and q+b<=3,
    "four_tail_height_twelve_four_covers": lambda h,a,b,q:(h,a,b,q)==(12,4,4,4),
    "four_tail_at_most_three": lambda h,a,b,q:a==4 and q+b<=3,
    "four_tail_at_four": lambda h,a,b,q:a==4 and q+b==4,
    "three_tail_at_most_three": lambda h,a,b,q:a==3 and q+b<=3,
    "three_tail_at_four": lambda h,a,b,q:a==3 and q+b==4,
    "four_tail_at_five_new": lambda h,a,b,q:a==4 and q+b==5,
    "three_tail_at_five_new": lambda h,a,b,q:a==3 and q+b==5,
    "four_tail_at_six_new": lambda h,a,b,q:a==4 and q+b==6,
    "three_tail_height_twelve": lambda h,a,b,q:(h,a,b,q)==(12,3,6,3),
    "two_tail_mixed_new": lambda h,a,b,q:a==2 and 2<=b<=7 and q==2,
    "four_tail_at_seven_new": lambda h,a,b,q:a==4 and q+b==7,
    "three_tail_at_six_new": lambda h,a,b,q:a==3 and q+b==6,
    "three_tail_at_seven_new": lambda h,a,b,q:a==3 and q+b==7 and q<=3,
    "three_tail_at_eight_new": lambda h,a,b,q:a==3 and q+b==8 and q<=3,
}
for name,pred in extra.items():
    group={x for x in row if pred(*x)}
    union|=group
    sizes[name]=dict(individual=len(group),union=len(union))
assert [v["union"] for v in sizes.values()]==[3, 9, 21, 36, 46, 53, 57, 59, 66, 68, 69, 70, 73, 77, 81, 82, 85, 86, 88, 89, 90, 93, 94, 96, 99, 101, 104, 105, 111, 114, 116, 118, 120]
assert not any(x[0]>=12 for x in row-union)
assert len(row-union)==0
print(json.dumps(dict(scope="integer coverage footprints; geometric realizability and terminal closure are not checked",
    outer_budgets=len(outer),profiles=len(row),height_histogram=dict(sorted(Counter(x[0] for x in row).items())),
    footprints=sizes,remaining_after_footprints=sorted(row-union),profiles_sorted=sorted(row)),sort_keys=True))
