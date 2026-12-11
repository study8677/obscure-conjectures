#!/usr/bin/env python3
"""Finite exact rational fixtures for the opposed-history calibration lemma.

Checks exact moving projection cancellation, positive normalized atom weights,
factor-two comparison, raw/normalized scale identity, and bounded calibration
rows with O(N^-2) row error. It does not certify the AWGN score hypotheses
or any asymptotic spherical-code statement.
"""
from fractions import Fraction as F
from itertools import product
from verify_guard_family_calibration import add, mix, scale, solve


def run(h, k, selector, n):
    dim = 1 + h + k
    axis = [tuple(F(i == j) for j in range(dim)) for i in range(dim)]
    y, e, f = axis[0], axis[1:1+h], axis[1+h:]
    w, u = F(1, n), F(1, n + selector)
    g, v = F(1, n**3), F(1, (n + selector)**3)
    c, eps = F(selector + 1, selector + 2), F(1, n**2)
    A = scale(1/w, add(scale(-c, y), scale(eps, add(*e, *f))))
    B = scale(1/u, add(y, scale(eps, e[0])))
    at = [F(j+2, sum(range(2, h+3))) for j in range(h+1)]
    bt = [F(k+2-j, sum(range(2, k+3))) for j in range(k+1)]

    def make(center, weights, gauge, rows):
        actual = [add(row, scale(eps, y)) for row in rows]
        x0 = add(center, scale(-1/gauge, mix(weights[1:], actual)))
        return [x0, *(add(x0, scale(1/gauge, a)) for a in actual)], actual

    xa, ee = make(A, at, g, e)
    xb, ff = make(B, bt, v, f)
    share, *r = solve([scale(u, B), *ee, *ff], scale(-w, A))
    assert abs(share-c) <= 2*dim*eps**2 and share > 0
    mu = u*share/w
    corrected_a = [at[i+1]+g*r[i]/w for i in range(h)]
    corrected_b = [mu*bt[j+1]+v*r[h+j]/w for j in range(k)]
    raw_a = [1-sum(corrected_a), *corrected_a]
    raw_b = [mu-sum(corrected_b), *corrected_b]
    total = 1+mu
    θ = [r/total for r in raw_a+raw_b]
    gauge = w*total
    assert sum(θ) == 1 and min(θ) > 0
    assert all(a <= 2*b and b <= 2*a for a,b in zip(at+[mu*z for z in bt], raw_a+raw_b))
    assert all(gauge*z == w*r for z,r in zip(θ, raw_a+raw_b))
    assert mix(θ, xa+xb) == (0,)*dim
    rows = [[0]*(h+1)+[u*z for z in bt]]
    for j in range(h):
        rows.append([-g]+[g if i==j else 0 for i in range(h)]+[0]*(k+1))
    for j in range(k):
        rows.append([0]*(h+1)+[-v]+[v if i==j else 0 for i in range(k)])
    for row, target in zip(rows, axis):
        found = mix(row, xa+xb)
        assert max(abs(x-z) for x,z in zip(found,target)) <= eps
        assert max(abs(x/(gauge*z)) for x,z in zip(row,θ)) < 52


if __name__ == "__main__":
    cases = list(product(range(1,5), range(1,5), range(1,6), range(12,32)))
    for args in cases:
        run(*args)
    print(f"{len(cases)} exact rational opposed-history fixtures passed")
