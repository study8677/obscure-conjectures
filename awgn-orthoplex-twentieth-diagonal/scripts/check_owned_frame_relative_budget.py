#!/usr/bin/env python3
"""Finite rational checks of the weighted Gram-inverse relative-budget step."""
from fractions import Fraction as F
from itertools import product
import json


def require(check, *details):
    if not check:
        raise ValueError(details)


def solve(A, b):
    n = len(b)
    R = [list(map(F, row)) + [F(x)] for row, x in zip(A, b)]
    for j in range(n):
        k = next(k for k in range(j, n) if R[k][j])
        R[k], R[j] = R[j], R[k]
        p = R[j][j]
        R[j] = [a / p for a in R[j]]
        for i in range(n):
            if i != j:
                q = R[i][j]
                R[i] = [a - q * b for a, b in zip(R[i], R[j])]
    return [row[-1] for row in R]


counts = {"matrices": 0, "relative_budget_cases": 0}
scales = (3, 6, 12, 24)
for N, shape in product(scales, range(4)):
    A, B = ((N, N), (N, N*N), (N*N, N), (N*N, 2*N*N))[shape]
    s = F(1, 3*N**3)
    a = F(B, A+B)
    b = 1-a
    P = a*A+b*B
    M = [A, B, 3, 2]  # two heavy owners, receiver, other finite owner
    require(s*s*sum(m*m for m in M) < F(1, 2), N, shape)
    for signs in ((1, 1, 1, 1), (-1, 1, -1, 1), (1, -1, -1, 1)):
        G = [[F(1) if i == j else signs[i]*signs[j]*s*s*M[i]*M[j]
              for j in range(4)] for i in range(4)]
        x = [signs[i]*s*P*M[i] for i in range(4)]
        q = solve(G, x)
        require(all(abs(q[i]) <= 2*s*P*M[i] for i in range(4)), N, shape, G, q)
        require(all(sum(G[i][j]*q[j] for j in range(4)) == x[i]
                    for i in range(4)), N, shape, G, q)
        counts["matrices"] += 1
        for da, db in product((F(0), F(1, 10), F(5), F(100)), repeat=2):
            y = [-signs[0]*s*min(da, A*3), signs[1]*s*min(db, B*3), F(0), signs[3]*6*s]
            u = abs(sum(w*z for w, z in zip(q, y)))
            gap = a*da+b*db
            require(u <= 4*s*s*(A*A+B*B)*gap + 24*s*s*P, N, shape, da, db, u)
            counts["relative_budget_cases"] += 1

counts["spanning_triple_balance_checks"] = 0
for rays in (((1, 0), (0, 1), (-1, -1)),
             ((3, 1), (1, 3), (-2, -1)),
             ((-1, 0), (1, 2), (1, -3))):
    def det(a, b):
        return a[0] * b[1] - a[1] * b[0]
    raw = [det(rays[(i+1) % 3], rays[(i+2) % 3]) for i in range(3)]
    require(all(v > 0 for v in raw) or all(v < 0 for v in raw), rays)
    lam = [F(v, sum(raw)) for v in raw]
    for mags in ((1, 1, 1), (1, 17, 1009), (5401, 9, 2), (11, 999, 4)):
        z = sum(w/m for w, m in zip(lam, mags))
        alpha = [(w/m)/z for w, m in zip(lam, mags)]
        p = sum(w*m for w, m in zip(alpha, mags))
        require(sum(alpha) == 1 and min(alpha) > 0, rays, mags)
        require(all(sum(alpha[i]*mags[i]*rays[i][j] for i in range(3)) == 0 for j in range(2)),
                rays, mags, alpha)
        require(all(p*m/aw == m*m/lw for m, aw, lw in zip(mags, alpha, lam)),
                rays, mags, alpha)
        counts["spanning_triple_balance_checks"] += 1

nearly_singular = [[F(1), F(3, 4)], [F(3, 4), F(1)]]
require(solve(nearly_singular, [1, -1]) == [F(4), F(-4)])
require(any(abs(y) > 2 for y in solve(nearly_singular, [1, -1])))
print(json.dumps({"finite_scales": list(scales), "profile_shapes": 4,
                  "counts": counts,
                  "negative_control": "dropping_smallness_can_break_weighted_inverse_factor_two",
                  "scope": "Abstract rational Gram matrices and score vectors, not sphere-code realization."},
                 indent=2, sort_keys=True))
