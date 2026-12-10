"""Exact rational regression for two-block contraction and score assembly.
The examples exercise the estimates' algebra, not all AWGN hypotheses.
"""
import hashlib
import random
from fractions import Fraction as F

from verify_one_sided_line_and_companion import dot, solve


def main():
    rng = random.Random(648120)
    digest = hashlib.sha256()
    for t in range(1, 1001):
        # Neither the A/S raw RHS nor its separate coefficients must tend to
        # zero. Only the weighted coefficient visible to a sharp test does.
        s, w, z = F(1, t**3), F(1, t**2), F(1, t**2)
        lam = mu = F(1, 2)
        D = 1/(w*z)
        Ma, Mb = mu*s*D, lam*s*D
        assert Ma == Mb == F(t, 2) and s*Ma/lam == F(1, t*t)

        # Exact physical Gram projected score and finite row-sum identity.
        n = rng.randrange(2, 7)
        c = F(1, 4*n)
        nu = [F(rng.randrange(1, 30), 10) for _ in range(n)]
        eta = F(1, 1000)
        W = [[F(i == j) for j in range(n)]+[eta*rng.randrange(-4, 5)]
             for i in range(n)]
        A = [[dot(a,b) for b in W] for a in W]
        assert all(sum(abs(F(i==j)-A[i][j])*nu[j] for j in range(n)) <= c*nu[i]
                   for i in range(n))
        rhs = [nu[i]*F(rng.randrange(-4, 5), 4) for i in range(n)]
        coeff = solve(A, rhs)
        assert all(abs(coeff[i]) <= 2*nu[i] for i in range(n))
        P = [rhs[i]-W[i][-1]*F(3, 7) for i in range(n)]+[F(3, 7)]
        Q = [F(rng.randrange(-50, 51), 71) for _ in range(n+1)]
        cq = solve(A, [dot(row, Q) for row in W])
        ResP = [P[i] - sum(W[j][i]*coeff[j] for j in range(n)) for i in range(n+1)]
        ResQ = [Q[i] - sum(W[j][i]*cq[j] for j in range(n)) for i in range(n+1)]
        C = dot(rhs, cq)
        assert dot(P, Q)-dot(ResP, Q) == C
        assert dot(P, Q)-dot(ResP, ResQ) == C

        # External row deficit charge for a two-owner corrected block.
        g = [F(rng.randrange(0, 150), 11), F(rng.randrange(0, 150), 11)]
        ww = [F(3, 7), F(4, 7)]
        owner = [rng.randrange(2) for _ in range(n)]
        eps, G, h = F(1, t+1), F(3, 2), F(1, 3)
        xx = [eps*ww[i]/s*F(rng.randrange(-9, 10), 9) for i in owner]
        yy = [G*s*h*g[i]*F(rng.randrange(-9, 10), 9) for i in owner]
        assert abs(dot(xx, yy)) <= n*G*eps*h*dot(ww, g)
        digest.update(repr((t, Ma, nu, coeff, C, dot(xx,yy))).encode())
    print(f"1000 exact Gram/weighted-row fixtures: {digest.hexdigest()}")


if __name__ == '__main__':
    main()
