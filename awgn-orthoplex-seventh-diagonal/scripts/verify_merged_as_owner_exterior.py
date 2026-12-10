"""Exact regression for AS-only projection, weighted charge, and exterior axes.

The generated rational frames and scalar bounds are only finite examples;
this script does not certify the sixth AWGN diagonal or its physical inputs.
"""
import hashlib
import random
from fractions import Fraction as F

from verify_one_sided_line_and_companion import dot, solve


def proj(W, z):
    c = solve([[dot(x, y) for y in W] for x in W], [dot(x, z) for x in W])
    return c, [z[i]-sum(cj*Wj[i] for cj, Wj in zip(c, W)) for i in range(len(z))]


def plus(x, y):
    return [a+b for a, b in zip(x,y)]


def main():
    rng = random.Random(648132)
    digest = hashlib.sha256()
    for k in range(1000):
        a, b = rng.randrange(1, 4), rng.randrange(1, 3)
        n = a+b
        d = n+3
        rate = F(1, 15+k)
        W = [[F(i==j) for j in range(n)]+[rate*rng.randrange(-4, 5) for j in range(3)]
             for i in range(n)]
        X = [[F(rng.randrange(-35,36), 77) for j in range(d)] for _ in range(3)]
        w = [F(rng.randrange(1, 10**rng.randrange(1, 7))) for _ in range(3)]
        w = [x/sum(w) for x in w]
        owner = [rng.randrange(2) for _ in range(a)]+[2]*b
        U = [w[0]*x+w[1]*y for x,y in zip(X[0], X[1])]
        V = [w[2]*x for x in X[2]]
        ca, P = proj(W[:a], U)
        cb, Q = proj(W[a:], V)
        c1, out = proj(W, plus(P,Q))
        ct = plus(ca+cb,c1)
        c_full, full = proj(W,plus(U,V))
        assert out == full and ct == c_full
        assert [dot(plus(P,Q),r) for r in W] == (
            [dot(Q,r) for r in W[:a]]+[dot(P,r) for r in W[a:]])
        assert all(dot(r, out) == 0 for r in W)

        z = [F(rng.randrange(-20,21), 38) for _ in range(d)]
        e = [F(rng.randrange(-20,21), 61) for _ in range(d)]
        K = 1+max(dot(x,z) for x in X)
        gaps = [K-dot(x,z) for x in X]
        E = max(rate*abs(c)/w[j] for c,j in zip(ct,owner))
        S = max([abs(dot(e,x))/(rate*g) for x,g in zip(X,gaps)] +
                [abs(dot(r,z))/(rate*gaps[i]) for r,i in zip(W,owner)])
        G = max(abs(dot(e,r))/(rate**2*gaps[i]) for r,i in zip(W,owner))
        D = dot(w,gaps)
        assert D == K-dot(plus(U,V),z)
        assert abs(dot(plus(U,V),z)-dot(out,z)) <= n*S*E*D
        assert abs(dot(e,out)) <= rate*(S+n*G*E)*D
        digest.update(repr((w,ct,out,S,G,E,D)).encode())
    print(f"1000 exact AS projection/exterior fixtures: {digest.hexdigest()}")


if __name__ == '__main__':
    main()
