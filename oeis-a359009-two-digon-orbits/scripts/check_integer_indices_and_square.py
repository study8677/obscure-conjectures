#!/usr/bin/env python3
"""Exact integer checks of the shifted phase indices, not a face count."""
import json
from itertools import combinations

pairs = 0
grids = 0
for m in range(1, 41):
    n = 4*m
    modulus = 16*m
    vertex_phase = lambda i: (4*i-6*m+2) % modulus
    for i,j in combinations(range(n),2):
        start,end,d = (i,j,j-i) if j-i <= 2*m else (j,i,4*m+i-j)
        assert 1 <= d <= 2*m
        center = 4*start-6*m+2+2*d
        assert (center-2*d)%modulus == vertex_phase(start)
        assert (center+2*d)%modulus == vertex_phase(end)
        if d == m:
            assert center == 4*start-4*m+2
        else:
            assert 1 <= abs(m-d) <= m
        pairs += 1
for m in range(1, 1001):
    extreme = 2*m-1
    seen_tips = set()
    for i in range(4*m):
        j = 2*i-2*m+1
        q = j if j <= 4*m else j-8*m
        assert -4*m <= q <= 4*m and q%2 == 1
        assert (2*q-2*j)%(16*m) == 0
        if abs(q) == extreme:
            seen_tips.add((i,q))
        else:
            assert abs(q)<extreme or abs(q)>=2*m+1
        grids += 1
    assert seen_tips == {(0,-extreme),(2*m-1,extreme)}
# Check the unshifted short chord center index, its parity and angle classes.
adjacent_pairs = signs = 0
for m in range(1, 41):
    n = 4*m
    for i,j in combinations(range(n),2):
        b,e,d = (i,j,j-i) if j-i <= n//2 else (j,i,n+i-j)
        alpha = (2*b+d+n)%(2*n)-n
        assert (alpha-d)%(2*n) == 2*b
        assert (alpha+d)%(2*n) == 2*e
        adjacent_pairs += 1
        if d == n//2:
            continue
        assert (alpha-d)%2 == 0
        if abs(alpha) == d:
            assert 0 in (b,e)
        else:
            assert 0 not in (b,e)
            assert abs(alpha) <= d-2 or abs(alpha) >= d+2
        assert (d+1)*2 <= n
        signs += 1

from fractions import Fraction as Q

def power(p, center, radius_squared):
    return sum((a-b)**2 for a,b in zip(p,center))-radius_squared

vertices = [(2,0),(0,2),(-2,0),(0,-2)]
carriers = set()
for a,b in combinations(vertices,2):
    carriers.add((tuple(Q(x+y,2) for x,y in zip(a,b)),
                  Q(sum((x-y)**2 for x,y in zip(a,b)),4)))
NE = ((1,1),2)
outer = ((0,0),4)
foreign = {((-1,1),2),((-1,-1),2),((1,-1),2)}
assert carriers == {NE,outer}|foreign
for p in [(2,0),(0,2)]:
    assert power(p,*NE) == power(p,*outer) == 0
anchor = (Q(3,2),Q(3,2))
assert power(anchor,*NE) < 0 < power(anchor,*outer)
assert all(power(anchor,*c)>0 for c in foreign)
assert power((0,0),*outer)<0
side_points = set()
outer_points = set()
for d in range(1,41):
    for a in range(1,41):
        t = Q(a,d)
        x = (1-t*t)/(1+t*t)
        y = 2*t/(1+t*t)
        p = (1+x+y,1-x+y)
        assert power(p,*NE)==0 < power(p,*outer)
        assert p not in vertices and all(power(p,*c)>0 for c in foreign)
        side_points.add(p)
        if t<1:
            q = (2*x,2*y)
            assert power(q,*NE)<0 == power(q,*outer)
            assert q not in vertices and all(power(q,*c)>0 for c in foreign)
            outer_points.add(q)
print(json.dumps({"phase_pair_and_adjacent_order_through_m":40,
    "shifted_phase_pair_checks":pairs,"adjacent_phase_pair_checks":adjacent_pairs,
    "adjacent_noncentral_angle_checks":signs,"central_index_checks":grids,
    "central_indices_through_m":1000,"square_unordered_pairs":6,"square_carriers":len(carriers),
    "square_checked_tips":2,"square_checked_anchor":1,"square_checked_origin":1,
    "square_arc_parameter_numerator_and_denominator_max":40,
    "square_rational_side_arc_points":len(side_points),"square_rational_outer_arc_points":len(outer_points)},
    sort_keys=True))
