#!/usr/bin/env python3
"""Exact planar profile fixtures. This is not an asymptotic proof."""
from itertools import combinations
from math import gcd

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def det(a, b):
    return a[0]*b[1]-a[1]*b[0]

def opposite(a, b):
    if det(a, b):
        return False
    assert dot(a, b) < 0
    p, q = -dot(a, b), dot(a, a)
    assert p > 0 and q > 0 and all(p*x+q*y == 0 for x,y in zip(a,b))
    return True

def main():
    u = tuple((x,y) for x in range(-3,4) for y in range(-3,4)
              if gcd(abs(x),abs(y)) == 1)
    finite = tuple((x,y) for x in range(-4,5) for y in range(-4,5))
    kinds = dict(bounded=0, one=0, independent=0, opposite=0, three=0, four=0)
    candidate_five = acute_pairs_tested = 0
    for n in range(6):
        for rays in combinations(u, n):
            if n == 5:
                candidate_five += 1
            if any(dot(a,b) > 0 for a,b in combinations(rays,2)):
                continue
            assert n <= 4, rays
            polar = [z for z in finite if all(dot(z,a) <= 0 for a in rays)]
            if n == 0:
                kind = "bounded"
            elif n == 1:
                kind = "one"
            elif n == 2:
                a,b = rays
                gram_det = dot(a,a)*dot(b,b)-dot(a,b)**2
                assert gram_det == det(a,b)**2
                if gram_det:
                    kind = "independent"
                    for x,y in combinations(polar,2):
                        assert dot(x,y) >= 0, (rays,x,y)
                        acute_pairs_tested += 1
                else:
                    assert opposite(a,b)
                    kind = "opposite"
                    assert all(dot(a,z) == 0 for z in polar)
            else:
                kind = {3:"three",4:"four"}[n]
            kinds[kind] += 1
    assert all(kinds.values())
    print(f"{len(u)} primitive integer directions and {len(finite)} finite polar sites")
    print(f"{candidate_five:,} five-ray subsets rejected; {acute_pairs_tested:,} finite-polar pair tests")
    print("nonacute subsets:", kinds)

if __name__ == "__main__":
    main()
