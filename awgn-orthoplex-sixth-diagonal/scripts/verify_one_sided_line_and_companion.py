"""Finite exact regression for the one-sided line and companion-deficit lemmas.

This checks generated rational identities and inequalities, not the AWGN
geometric hypotheses, quantifiers over sequences, nor the open diagonal.
"""
import hashlib
import random
from fractions import Fraction as F


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def solve(a, b):
    """Independent Gauss-Jordan solve over the rationals."""
    n = len(b)
    q = [list(row) + [value] for row, value in zip(a, b)]
    for k in range(n):
        p = next(i for i in range(k, n) if q[i][k] != 0)
        q[p], q[k] = q[k], q[p]
        piv = q[k][k]
        q[k] = [x / piv for x in q[k]]
        for i in range(n):
            if i != k:
                mul = q[i][k]
                q[i] = [x - mul*y for x, y in zip(q[i], q[k])]
    return [row[-1] for row in q]


def main():
    rng = random.Random(648102)
    digest = hashlib.sha256()
    for j in range(800):
        n = rng.randrange(2, 7)
        diverging = j % 3
        L = [F(rng.randrange(1, 20), 20) for _ in range(n)]
        c = [F(-rng.randrange(0, 40), 13) for _ in range(n)]
        if diverging:
            i = rng.randrange(n)
            L[i] = 0
            c = [F(0)] * n
            c[i] = F(-rng.randrange(1, 40), 13)
        assert all(c[k] <= 0 for k in range(n))
        assert all(L[k] * L[l] != 0 or c[k] * c[l] <= 0
                   for k in range(n) for l in range(n) if k != l)
        if diverging:
            assert [k for k, x in enumerate(L) if x == 0] == [i]
            assert all(c[k] == 0 for k in range(n) if k != i)
        else:
            assert all(c[k] / L[k] * c[l] / L[l] >= 0
                       for k in range(n) for l in range(n))
        beta = [F(rng.randrange(1, 12)) for _ in range(n)]
        beta = [x / sum(beta) for x in beta]
        deficits = [F(rng.randrange(0, 100), 47) for _ in range(n)]
        D = dot(beta, deficits)
        h = F(1, 2 + j)
        assert all(h * beta[k] * deficits[k] <= h * D for k in range(n))

        # Exact small Gram perturbation. Its i-th row RHS is zero,
        # but projection coefficients on that row need not be zero.
        sN = [F(rng.randrange(1, 70), 1000) for _ in range(n)]
        W = [[F(k == l) for l in range(n)] + [sN[k]] for k in range(n)]
        gram = [[dot(x, y) for y in W] for x in W]
        i = rng.randrange(n)
        Q = [F(rng.randrange(-70, 71), 100) for _ in range(n + 1)]
        Q[i] = -sN[i] * Q[-1]
        b = [dot(x, Q) for x in W]
        assert b[i] == 0
        coeff = solve(gram, b)
        assert [dot(row, coeff) for row in gram] == b
        charge = sN[i] * dot(sN, list(map(abs, coeff)))
        assert abs(coeff[i]) <= charge
        # Three exact directions. The third direction corrects the
        # coordinate solve, but is never given physical source mass.
        eps = F(1, 100 + j)
        C = [[F(k == l) + eps*F(rng.randrange(-3, 4))
              for l in range(3)] for k in range(3)]
        expected = [F(3, 2), eps, -2*eps]
        target = [dot(row, expected) for row in C]
        x = solve(C, target)
        w, u, z = F(1, j+2), F(1, (j+2)**2), F(1, j+5)
        am = F(3, 7)
        r = x[0] * z / w
        changed = am + x[1] * u / w
        assert r > 0 and w*r/z == x[0]
        assert 3*am/4 <= changed <= 5*am/4
        for k in range(3):
            b, a1, e = C[k][0]/z, C[k][1]/u, C[k][2]
            a0 = (-target[k]/w - am*a1) / (1-am)
            assert (1-am)*a0 + changed*a1 + r*b == -x[2]*e/w
        digest.update(repr((L, c, deficits, D, coeff, charge, x, changed)).encode())
    print(f"800 exact one-sided/companion/Gram fixtures: {digest.hexdigest()}")


if __name__ == "__main__":
    main()
