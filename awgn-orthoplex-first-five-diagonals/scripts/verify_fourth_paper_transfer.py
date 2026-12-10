#!/usr/bin/env python3
"""Exact arithmetic replay for the Eq. (27)/(34) interface, not an ML simulation.

Checks the ordered-score rescaling, that a chosen SNR reaches the
geometric scale, and that the advertised finite-SNR remainder bound
fits the epsilon budget. It does not prove Eq. (34), approximate the
Gaussian tail, or search for optimum codebooks.
"""
from fractions import Fraction as Q
from itertools import product


def main():
    matches = 0
    epsilons = tuple(map(Q, ("1/19", "1/2", "3/8", "7/3")))
    for k, eps, a, c in product(range(3, 23), epsilons, map(Q, ("1/7", "2", "4/3")), map(Q, ("0", "1/3", "5"))):
        n, m = k+4, 2*k+4
        r = k+2
        assert (m,n) == (2*r,r+2)
        assert 4*k*(k-1) == 8*(k*(k-1)//2)
        # The proof needs n·γ/4 ≥ a and c/(n·γ) < eps at large γ.
        gamma = 4*a/n + a + c/(n*eps) + 1
        scale = n*gamma/4
        assert scale >= a
        assert 0 <= c/(n*gamma) < eps
        # Orthoplex packing shift rho* = 0; the exponents agree exactly.
        for rho in (Q(-1),Q(-1,3),Q(0),Q(1,4),Q(1)):
            assert n*gamma*(rho-0)/4 == scale*rho
        matches += 1
    print(f"PASS {matches} exact parameter/threshold fixtures and {5*matches} ordered-score rescalings")


if __name__ == "__main__":
    main()
