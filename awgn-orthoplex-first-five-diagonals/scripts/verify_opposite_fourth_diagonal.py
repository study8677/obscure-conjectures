#!/usr/bin/env python3
"""Exact finite fixtures for the opposite-two scalar reduction; not an asymptotic proof."""
from fractions import Fraction as Q
from itertools import combinations, product

def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))

def graph(v, slopes):
    return tuple(-dot(g, v) for g in slopes) + tuple(v)

count = 0
for p, q in product(range(-2, 3), repeat=2):
    D = p*p + q*q
    if not D:
        continue
    for n, m, h, k, tilt in product((3, 7, 20), (4, 9), (-2, 0, 3), (-4, 1), (1, 5)):
        slopes = ((Q(1, tilt), Q(-1, 2*tilt)), (Q(2, tilt), Q(1, tilt)),
                  (0, 0), (0, 0), (Q(1, 3*tilt), Q(1, 2*tilt)))
        f = (-q, p)
        A = (n*p+h*f[0], n*q+h*f[1])
        B = (-m*p+k*f[0], -m*q+k*f[1])
        w1, w2 = Q(1, 1+sum(map(abs, A))), Q(1, 1+sum(map(abs, B)))
        raw = (-w2*dot(B, (p,q))*w1, w1*dot(A, (p,q))*w2)
        a, b = (u/sum(raw) for u in raw)
        assert a > 0 and b > 0 and a+b == 1
        G = tuple(a*x+b*y for x, y in zip(graph(A, slopes), graph(B, slopes), strict=True))
        zeta = dot(G[-2:], f)
        assert dot(G[-2:], (p,q)) == 0
        F = graph(f, slopes)
        assert G == tuple(Q(zeta, D)*x for x in F)
        for r in ((1, 0), (-1, 1), (0, -2), f):
            V = graph(r, slopes)
            assert dot(G, V) == zeta*Q(dot(F, V), D)
        count += 1
print(f"PASS {count} moving-normal cancellations with four exact projection scores each")

count = 0
E = tuple(combinations(range(4), 2))
for u in product(range(-3, 4), repeat=4):
    # Independently try all triples of edges, without the Lean sign-group selector.
    good = next((edges for edges in combinations(E, 3)
                 if sum(u[i]*u[j] for i, j in edges) >= 0), None)
    assert good is not None
    for assignment in product((0, 1), repeat=3):
        lift = [(assignment[j-1] if i == 0 else i+1, j+1) for i, j in good]
        rho = lambda i: max(0, i-1)
        assert [(rho(i), rho(j)) for i, j in lift] == list(good)
        assert len({frozenset(edge) for edge in lift}) == 3
    count += 1
print(f"PASS {count} scalar quadruples with all eight edge-lift choices each")

count = 0
for K, actual, a, b, ratio in product((0, 2, 5), range(-8, 1),
                                      (Q(0), Q(1, 4), Q(1, 2), Q(1)),
                                      (Q(0), Q(1, 7), Q(2)), (Q(-1), Q(0), Q(1))):
    U = K + actual
    W = U + ratio*(a*(K-U)+b)
    assert abs(U-W) <= a*(K-U)+b and W <= K+b
    if a <= Q(1, 2):
        L = W-1
        assert K-U <= 2*(K-L+b)
    count += 1
print(f"PASS {count} exact relative-error absorption fixtures")
