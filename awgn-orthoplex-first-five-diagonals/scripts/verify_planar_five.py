#!/usr/bin/env python3
"""Recheck the auxiliary five-point selector and a relaxation counterexample.

The selector check covers all 1,024 binary sign patterns, discarding those
which would require four pairwise strictly negative planar vectors.
Then it checks all five-point multisets over a finite rational grid.
The relaxation check uses independently evaluated 3D dot products and exact
rational formulas, not simulated exponentials or physical code constraints.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product

def dot(x, y):
    return sum(a*b for a,b in zip(x,y))

edges = tuple(combinations(range(5), 2))
foursets = tuple(combinations(range(5), 4))
legal, disjoint_two = 0, 0
for mask in range(1 << len(edges)):
    plus = [e for i,e in enumerate(edges) if mask >> i & 1]
    if any(not any(e[0] in s and e[1] in s for e in plus) for s in foursets):
        continue
    legal += 1
    if len(plus) < 3:
        if len(plus) != 2 or set(plus[0]) & set(plus[1]):
            raise AssertionError(plus)
        disjoint_two += 1

grid = tuple(product(tuple(map(F, (-2,-1,0,1,2))), repeat=2))
grid_cases, hard = 0, 0
for points in combinations_with_replacement(grid, 5):
    s = {e:dot(points[e[0]],points[e[1]]) for e in edges}
    top = sorted(s.values(), reverse=True)[:3]
    assert sum(top) >= 0, (points, top)
    plus = [e for e,v in s.items() if v >= 0]
    if len(plus) == 2:
        hard += 1
        (a,b),(c,d) = plus
        r = next(iter(set(range(5))-{a,b,c,d}))
        perp = lambda i: points[r][0]*points[i][1]-points[r][1]*points[i][0]
        i = min((a,b),key=lambda i:abs(perp(i)))
        j = min((c,d),key=lambda j:abs(perp(j)))
        assert s[(a,b)]+s[(c,d)]+2*dot(points[i],points[j]) >= 0
    grid_cases += 1

checked = 0
for x in range(2, 251):
    t, a, b, y = F(1,x),F(x**6),F(x**2),F(1,x**3)
    p = [(a,-a*t*t/2,a*t),(-a,-a*t*t/2,a*t),
         (0,b,-b*t),(0,-b,-b*t),(0,y,0)]
    s = {e:dot(p[e[0]],p[e[1]]) for e in edges}
    assert s == {
       (0,1): -a*a+(a*t)**2+(a*t*t/2)**2,
       (0,2): -3*F(x**6,2), (1,2): -3*F(x**6,2),
       (0,3): -F(x**6,2), (1,3): -F(x**6,2),
       (0,4): -F(x,2), (1,4): -F(x,2),
       (2,3): -b*b+(b*t)**2, (2,4): F(1,x), (3,4): -F(1,x),
    }
    for u in p:
        assert u[2]**2 <= t*t*(u[0]**2+u[1]**2)
    assert max(s.values()) <= 1 and sum(sorted(s.values(),reverse=True)[:3]) < 0
    checked += len(s)
print(f"PASS {legal}/1024 admissible abstract sign graphs, exactly {disjoint_two} hard labeled graphs")
print(f"PASS {grid_cases} grid multisets, {hard} disjoint-two nonnegative-edge cases")
print(f"PASS {checked} exact relaxation family pair identities plus cap and relative-error checks")
