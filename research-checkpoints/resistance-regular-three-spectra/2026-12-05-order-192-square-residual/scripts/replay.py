#!/usr/bin/env python3
"""Replay all integer anchor-dot and residual population checks."""
import json
from itertools import product
from pathlib import Path
ABS = Path(__file__).resolve().parents[1]
CASES = ((2, 2, 0), (2, 2, 1), (2, 4, 0), (2, 4, 1), (2, 4, 2),
         (4, 4, 0), (4, 4, 1), (4, 4, 2), (4, 4, 3))
def compute():
    rows = []
    for a, b, c in CASES:
        blocks = {}
        for q in (2, 4):
            blocks[str(q)] = [[u,v] for u,v in product(range(-4,5),repeat=2)
                if u*u<=a*q and v*v<=b*q and
                b*u*u-2*c*u*v+a*v*v==q*(a*b-c*c)]
        rows.append(dict(anchors=[a,b,c], dots=blocks))
    # Derive 2t = d^3+2d^2+18d-36(d^2+d)+368d-960+5-l.
    d = 18
    twice_t_const = d**3+2*d*d+18*d-36*(d*d+d)+368*d-960+5
    assert twice_t_const == 161
    triangle_cap = twice_t_const//2
    triangle_floor = 14*13//2 - 14//2
    assert triangle_floor > triangle_cap
    # D = Z+4, with equal diagonal parity populations and
    # each occupied corner at least 12. All eight sign-count constraints
    # at the population level can be reconstructed from the four corners.
    feasible = []
    D_min, Z_min = 124, 124
    for a,b,c,d in product((0,*range(12,33)),repeat=4):
        if a+d!=b+c or a*d or b*c: continue
        axis = [32-a-b,32-c-d,32-a-c,32-b-d]
        D = a+b+c+d
        Z = D-4
        if min(*axis,Z)<0: continue
        assert sum(axis)+D+Z==124
        feasible.append([a,b,c,d])
        D_min, Z_min = min(D_min,D),min(Z_min,Z)
    assert (D_min,Z_min)==(24,20)
    assert len(feasible)==20
    assert {sum(v)//2 for v in feasible}==set(range(12,17))
    return dict(anchor_cases=rows, rectangular_triangle_bounds=[triangle_floor,triangle_cap],
                feasible_corner_counts=feasible, minimum_diagonal=D_min,minimum_zero_high=Z_min)
if __name__=='__main__':
    from sys import argv
    out=compute()
    if argv[1:]==['--emit']:
        print(json.dumps(out,separators=(',',':')))
    else:
        if out!=json.loads((ABS/'certificates'/'exact.json').read_text()):
            raise SystemExit('certificate mismatch')
        print('9 anchor cases; rectangular model excluded;',len(out['feasible_corner_counts']),
              'corner-count patterns; at least 24 diagonal and 20 zero high rows')
