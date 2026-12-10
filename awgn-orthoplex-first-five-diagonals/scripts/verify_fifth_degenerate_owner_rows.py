#!/usr/bin/env python3
"""Exact test of the clipped heavy-owner row envelope, not the whole conjecture."""
from fractions import Fraction as F
from random import Random


def main():
    rng = Random(7_350_201)
    def q():
        return F(rng.randrange(0, 41), rng.randrange(1, 23))
    count = rows = 0
    for _ in range(840):
        rho = q() * rng.choice((-1, 1))
        eta = max(0, -rho)
        theta, gamma = 1 / (1 + eta), eta / (1 + eta)
        assert theta > 0 and gamma >= 0 and theta + gamma == 1
        assert theta * rho + gamma >= 0
        kappa, L, H, ell, D, J = (q() for _ in range(6))
        E = (L + gamma * H) * F(rng.randrange(0, 101), 100) / theta
        got = F(0)
        n = rng.randrange(1, 18)
        for _ in range(n):
            jitter = lambda: F(rng.randrange(-100, 101), 100)
            g = (kappa * E + J) * jitter()
            h = L * H * ell * jitter()
            u = ell * D * jitter()
            got += (theta * g + gamma * h) * u
        cap = n * ((kappa * H + L * H * ell) * ell * (gamma * D) +
                   (kappa * L + theta * J) * ell * D)
        assert abs(got) <= cap
        count += 1
        rows += n
    print(f"PASS {count} signed clipping tests, {rows} exact heavy-owner rows")


if __name__ == "__main__":
    main()
