#!/usr/bin/env python3
"""Exact finite clipping and two-macro frame checks, without sphere realizability."""
from fractions import Fraction as F
from itertools import product
import json


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def solve(mat, rhs):
    rows = [list(map(F, row)) + [F(v)] for row, v in zip(mat, rhs)]
    for j in range(len(rows)):
        i = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[j], rows[i] = rows[i], rows[j]
        c = rows[j][j]
        rows[j] = [v/c for v in rows[j]]
        for i in range(len(rows)):
            if i != j:
                c = rows[i][j]
                rows[i] = [a-c*b for a, b in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


counts = {"clipping": 0, "frame_matrices": 0, "joint_and_weighted_member_budgets": 0}
for K, d, a, b, H, t in product((0, 2, 11), (0, 1, 9, 100),
                                (F(0), F(1, 6), F(1, 2)),
                                (F(0), F(1, 5)), (1, 17, 113), (-1, 0, 1)):
    rho = F(K-d + t*(a*d+b), H)
    theta = F(1)/(1+max(-rho, 0))
    gamma = 1-theta
    require(theta > 0 and gamma >= 0 and theta+gamma == 1, K, d, rho)
    require(theta*d <= 2*(K+b)+2*gamma*H, K, d, rho)
    require(0 <= (theta*rho+gamma)*H <= K+b, K, d, rho)
    counts["clipping"] += 1

IB, IA, IF = (2, 3), (0, 1), (4,)
for N, layout, signs, phase in product(
        (4, 8, 16), range(4),
        ((1, 1, 1, 1, 1), (1, -1, 1, -1, 1)), range(4)):
    H = ((N, N, N, N), (N*N, N, N, N*N),
         (N, 2*N*N, 2*N*N, N), (2*N*N, N, N*N, N))[layout]
    M = list(H) + [3]
    s = F(1, 4*N**3)
    aa = [F(M[1], M[0]+M[1]), F(M[0], M[0]+M[1])]
    bb = [F(M[3], M[2]+M[3]), F(M[2], M[2]+M[3])]
    P = sum(a*M[i] for a, i in zip(aa, IA))
    Q = sum(b*M[j] for b, j in zip(bb, IB))
    require(s*s*sum(m*m for m in M) < F(1, 2), M, s)
    D = {(i,j): F((i+2*(j-2)+phase) % 4, 3)*M[i]*M[j]
         for i, j in product(IA, IB)}
    def e(i, j):
        if i == j:
            return F(1)
        return signs[i]*signs[j]*s*s * D.get((min(i,j), max(i,j)), M[i]*M[j])
    G = [[e(i, j) for j in range(5)] for i in range(5)]
    x = [signs[j]*s*(sum(a*D[i,j] for a, i in zip(aa, IA))
                            if j in IB else P*M[j]) for j in range(5)]
    d = sum(a*b*D[i,j] for (a,i),(b,j) in product(zip(aa,IA),zip(bb,IB)))
    Y = [[signs[i]*s*(D[i,j] if i in IA else 0 if i == j else M[i]*M[j])
          for i in range(5)] for j in IB]
    y0, y1 = [[b*v for v in row] for b,row in zip(bb,Y)]
    total_a = sum(M[i]**2 for i in IA)
    total_b = sum(M[i]**2 for i in IB)
    total_f = sum(M[i]**2 for i in IF)
    bound = ((4*s*s*(total_a+total_b)+16*s**4*total_a*total_b)*d
              +4*s*s*P*Q*total_f+4*s**4*P*Q*total_a*total_f)
    for y in ([a+b for a,b in zip(y0,y1)], y0, y1):
        q = solve(G, y)
        require(all(sum(row[i]*q[i] for i in range(5)) == y[j]
                    for j, row in enumerate(G)), G, y)
        require(abs(sum(a*b for a,b in zip(x,q))) <= bound, M, G, x, y, bound)
        counts["joint_and_weighted_member_budgets"] += 1
    counts["frame_matrices"] += 1

# Orthogonality of two macros alone does not make either one small.
u, v, f = (10,0), (0,10), (1,0)
dot = lambda a,b: sum(x*y for x,y in zip(a,b))
require(dot(u,v) == 0 and dot(u,f) == 10)
print(json.dumps({"counts": counts,
                  "negative_control": "macro_orthogonality_does_not_control_finite_receiver",
                  "scope": "Rational algebra and abstract frames; no moving sphere-code claim."},
                 indent=2, sort_keys=True))
