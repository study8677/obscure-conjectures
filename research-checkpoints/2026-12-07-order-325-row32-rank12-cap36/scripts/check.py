#!/usr/bin/env python3
"""Replay the order-38 degree screen and the exact terminal degree fixture."""
from itertools import combinations
from math import comb

orders38 = set()
for e in range(0,29,2):
    q=38-e
    for l in range(1,5):
        for d in range(4):
            for f in range(9):
                if (d+l>=4 and d<=comb(f,2) and e+d<=28
                    and q+6*l<=28 and q+7*l+(4-l)*f<=32
                    and q<=2*(8-f)+2*(28-e-d)):
                    orders38.add((e,q,l,d,f))
assert orders38=={(22,16,1,3,3)}
Jpairs=list(combinations(range(4),2))
for pair in Jpairs:
    opposite=set(range(4))-set(pair)
    assert (0 in pair)+(0 in opposite)==1
fixture_count=0
for extra in combinations(combinations(range(5),2),3):
    deg=[sum(v in edge for edge in extra) for v in range(5)]
    if deg != [2,1,1,1,1]:
        continue
    fixture_count+=1
    I=[7-x for x in deg]+[5]*3
    HH=sum(comb(x,2) for x in I)
    HL=6*(22-5-5)+sum(I[i]+I[j] for i,j in extra)+I[0]
    LL=comb(10,2)-3
    assert (HH,HL,LL)==(100,111,42)
    assert HH+HL+LL==253<(488+22)//2
assert fixture_count==6
print(f"{sorted(orders38)=}; triangle_upper=253; required=255")
