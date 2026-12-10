#!/usr/bin/env python3
"""Finite exact checks of the fifth-diagonal local scalar inequalities.

Does not test the unbounded one-triple geometry, code optimization, or
the fifth diagonal as a whole. Singleton tests include arbitrary signed
projected scores; weighted tests use the clipped tangent function.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def rational_split(t):
    return 2*t/(1+t*t), (1-t*t)/(1+t*t)


def singleton_fixtures():
    count = Counter()
    for a0,b0,s,q in product(range(-8,9), range(-8,9),
                               (Q(1,3),Q(2),Q(300)),
                               (Q(-123),Q(-1,5),Q(0),Q(1,2),Q(70))):
        a,u = rational_split(Q(a0,100))
        b,v = rational_split(Q(b0,100))
        delta = max(abs(a),abs(b))
        x = q*u*v+s*a*b
        K = max(0,s*a,s*b,x)
        assert delta <= Q(1,4)
        assert u*u == 1-a*a and v*v == 1-b*b
        assert -K*delta <= s*a*b
        assert 0 < u <= 1 and 1-delta <= u
        assert 0 < v <= 1 and 1-delta <= v
        assert q <= x + 7*K*delta
        assert max(0,1+q) <= max(0,1+x)+7*K*delta
        count["opposite" if a*b < 0 else "nonnegative product"] += 1
    return count


def weighted_fixtures():
    rng = Random(202612100650)
    n = 0
    for a,b in product((2,3,4),(2,3,4)):
        for _ in range(240):
            def weights(size):
                while True:
                    w = [rng.randint(1,12) for _ in range(size)]
                    if 2*max(w) <= sum(w):
                        return [Q(x,sum(w)) for x in w]
            p,q = weights(a),weights(b)
            scores = [[Q(rng.randint(-66,31),rng.randint(1,9)) for _ in q] for _ in p]
            avg = sum(p[i]*q[j]*scores[i][j] for i,j in product(range(a),range(b)))
            clipped = sum(max(0,1+x) for row in scores for x in row)
            assert 4+4*avg <= clipped
            n += 1
    return n


if __name__ == "__main__":
    counts = singleton_fixtures()
    print(f"PASS {sum(counts.values())} singleton score comparisons ({counts['opposite']} opposite signs)")
    print(f"PASS {weighted_fixtures()} rational weighted block-edge tangent inequalities")
