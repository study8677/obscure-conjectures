#!/usr/bin/env python3
"""Finite rational tail samples and a missing-floor negative control."""
from fractions import Fraction as Q
from itertools import product
import json


def require(ok):
    if not ok:
        raise ValueError("finite frame-tail test failed")


env = errors = 0
for coeff, C, tol in product(
        ((1,), (0, 2), (3, -9, 1), (2**18, 1, -2**7)),
        (Q(0), Q(1, 2), Q(3)),
        (Q(1, 4), Q(1, 9), Q(1, 100))):
    scale = C * sum(x*x for x in coeff)
    N = 1 + max(1, scale // tol)
    for t in (N,N+1,2*N,7*N):
        envelope = C * sum(Q(x,t)**2 for x in coeff)
        require(0 <= envelope < tol)
        env += 1

for K, floor, tol, direction, raw_point in product(
        (Q(0), Q(3)), (Q(-1), Q(-81,7), Q(-112**6)),
        (Q(1,4),Q(1,9),Q(1,100)), (Q(-1),Q(0),Q(1)), (Q(0),Q(1,2),Q(1))):
    N = max(3,1+(2*(K-floor)) // tol)
    for t in (N,N+1,2*N,7*N):
        e = Q(1,t)
        raw = floor + raw_point*(K-floor)
        local = raw + direction*e*(K-raw)
        # Shift the lower comparison floor to cover any negative correction.
        effective_floor = floor - (K-floor)/2
        require(local >= effective_floor and abs(local-raw)<=e*(K-raw))
        require(abs(local-raw)<= 2*e*(K-effective_floor))
        require(abs(local-raw)<tol)
        errors += 1

for t in (2, 13, 10**6):
    raw, local, eps = -t, 1-t, Q(1,t)
    require(abs(local-raw)==eps*(0-raw)==1)
print(json.dumps(dict(
    squared_row_envelope_samples=env,
    bounded_relative_error_tail_samples=errors,
    negative_control="vanishing relative coefficient with an unbounded-below local score can leave constant error",
    scope="finite samples of explicit rational tails only; not a proof for arbitrary sequences"
),sort_keys=True,indent=2))
