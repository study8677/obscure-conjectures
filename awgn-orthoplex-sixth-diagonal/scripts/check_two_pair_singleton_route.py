#!/usr/bin/env python3
"""Exact finite fixtures for the initial two-pair/singleton route.

Tests hand-built projections in dimension three, not the original
AWGN problem, and does not test the existence of owner packets.
"""
from fractions import Fraction as F
from hashlib import sha256
from random import Random

r = Random(1400)
digest = sha256()
checks = 0
for fixture in range(900):
    n = r.randrange(2, 10000)
    c, d = (F(r.randrange(1, 80), r.randrange(1, 80)) for _ in range(2))
    y = c*n
    mode = fixture % 3
    if mode == 0:
        # Both macros bounded; finite controls share the permitted cone.
        x = [-c/n, -d/(n+1), -c/(n+2), -d/(n+3)]
        raw = [q+F(1, n**4) for q in x]
        assert all(q < 0 for q in x)
    else:
        # The selected macro diverges, the other and finite controls vanish.
        x = [-c*n, d/n**2, -d/n**2, c/n**2]
        raw = [q for q in x]
        if mode == 2:
            x[0], x[1] = x[1], x[0]
            raw[0], raw[1] = raw[1], raw[0]
        a = mode-1
        z = 1/(1+abs(x[a]))
        assert abs(z*x[a]+1) == z
        assert abs(1/(1+abs(x[1-a]))-1) < abs(x[1-a])
        assert abs(x[0]*x[1]) == c*d/n
    # Cross-deficit and normalized sign, exactly, for all unordered pairs
    # and all singleton tests. Bound chosen from parameters, not outcomes.
    K = 2+(c+d)**2
    for i in range(len(x)):
        for j in range(i+1,len(x)+1):
            projected = x[i]*(x[j] if j<len(x) else y)
            score = raw[i]*(raw[j] if j<len(x) else y)
            eps = 1/F(n)
            assert score <= K
            assert abs(score-projected) <= eps*(K-score)
            if mode == 0 and j < len(x):
                assert projected >= 0
            digest.update(f"{score},{projected};".encode())
            checks += 1
print(f"PASS: {checks} exact rational score fixtures, SHA256 {digest.hexdigest()}")
