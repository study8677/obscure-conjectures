#!/usr/bin/env python3
"""Finite rational checks of the D4 polar, retuning, and inverse identity."""
from fractions import Fraction as Q
from itertools import product
import json


def checked(condition):
    if not condition:
        raise ValueError("exact rational check failed")


def linear(a, x, b, y):
    return tuple(a * u + b * v for u, v in zip(x, y))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mv(mat, x):
    return tuple(dot(row, x) for row in mat)


def solve(mat, rhs):
    rows = [list(map(Q, row)) + [Q(c)] for row, c in zip(mat, rhs)]
    for j in range(len(rows)):
        i = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        p = rows[j][j]
        rows[j] = [a/p for a in rows[j]]
        rows = [row if i == j else [a-row[j]*b for a, b in zip(row, rows[j])]
                for i, row in enumerate(rows)]
    return tuple(row[-1] for row in rows)


probes = ((1, 0), (0, 1), (1, 1), (2, 1), (1, 3))
polar = 0
for c, u, v in product(map(Q, (0, "-1/4", "-1/3", "-3/4")), probes, probes):
    mat = ((1, c), (c, 1))
    score = dot(u, solve(mat, v))
    checked(score >= 0)
    checked((score == 0) == (c == 0 and dot(u, v) == 0))
    polar += 1


def retune(axis, singleton, normal1, normal2, cross, L, left, right, M):
    mean = linear(-L, singleton, L, cross)
    first = linear(1, mean, left, axis)
    second = linear(1, mean, -right, axis)
    eta, xi, z1, z2 = solve(tuple(zip(axis, singleton,
                                      tuple(-u for u in normal1), tuple(-v for v in normal2))),
                            tuple(-u/L for u in mean))
    p = (right + L*eta)/(left+right)
    tau = L*xi/M
    lam = 1/(1+tau)
    weights = (lam*p, lam*(1-p), lam*tau)
    checked(min(weights) > 0 and sum(weights) == 1)
    merged = linear(1, linear(weights[0], first, weights[1], second),
                    weights[2]*M, singleton)
    checked(merged == linear(lam*L*z1, normal1, lam*L*z2, normal2))
    checked(weights[2]*M == lam*L*xi)
    return merged


units = tuple(tuple(Q(i == j) for j in range(4)) for i in range(4))
retunes = 0
for n, j in product((5, 8, 13, 21, 34), (1, 2, 3, 4)):
    a, d, b, e = units
    h = Q(1, n)
    a_now, d_now = linear(1, a, h, e), linear(1, d, h, b)
    b_now, e_now = linear(1, b, h, d), linear(1, e, h, a)
    x = retune(a_now, d_now, b, e, linear(h, a, 2*h, e),
               n, n**2, n**(2+j), n**j)
    y = retune(b_now, e_now, a, d, linear(-h, b, h, d),
               2*n, n**(2+j), 2*n**2, 2*n**(5-j))
    checked(dot(x, y) == 0)
    retunes += 1

full_support = 0
for n, c, j in product((5, 8, 13, 21, 34), (Q(0), Q(-1, 3), Q(-2, 3)), (1, 2, 3)):
    a, d, b, e0 = units
    e = linear(1, e0, c, d)
    h = Q(1, n)
    a_now, d_now, e_now = linear(1, a, h, b), linear(1, d, -h, a), linear(1, e, 2*h, a)
    mean = linear(1, linear(-n, d_now, -2*n, e_now), 1, linear(1, a, 2, b))
    ml, mr, md, me = n*n, n**(2+j), n**j, n**(4-j)
    left, right = linear(1, mean, ml, a_now), linear(1, mean, -mr, a_now)
    eta, xi_d, xi_e, z = solve(tuple(zip(a_now, d_now, e_now, tuple(-u for u in b))),
                              tuple(-u/n for u in mean))
    p = (mr+n*eta)/(ml+mr)
    tau_d, tau_e = n*xi_d/md, n*xi_e/me
    lam = 1/(1+tau_d+tau_e)
    weights = (lam*p, lam*(1-p), lam*tau_d, lam*tau_e)
    checked(min(weights) > 0 and sum(weights) == 1)
    mixed = linear(1, linear(weights[0], left, weights[1], right),
                   1, linear(weights[2]*md, d_now, weights[3]*me, e_now))
    checked(mixed == tuple(n*lam*z*t for t in b))
    checked(weights[2]*md == lam*n*xi_d and weights[3]*me == lam*n*xi_e)
    full_support += 1


boundary = 0
for n, md_growth, me_growth, broad_residual in product(
        (8, 13, 21, 34), (1, 2, 3), (1, 2), (False, True)):
    a, d, b, e = units
    h = Q(1, n)
    a_now, d_now, e_now = linear(1, a, h, b), linear(1, d, -h, a), linear(1, e, 2*h, a)
    ml, mr, md, me = n**4, n**5, n**md_growth, n**me_growth
    L = Q(n*n)
    J0 = Q(n if broad_residual else 1)
    mean = linear(-L, d_now, -J0, e)
    first, second = linear(1, mean, ml, a_now), linear(1, mean, -mr, a_now)
    lam = 1/(1+L/md)
    theta1 = (lam*Q(mr, ml+mr), lam*Q(ml, ml+mr), lam*L/md)
    mid = linear(1, linear(theta1[0], first, theta1[1], second), theta1[2]*md, d_now)
    checked(mid == tuple(-lam*J0*x for x in e))
    J = lam*J0
    eta, xi_d, xi_e, z = solve(tuple(zip(a_now, d_now, e_now, tuple(-u for u in b))),
                              tuple(-u/J for u in mid))
    delta = J*eta/(ml+mr)
    unnormalized = (theta1[0]+delta, theta1[1]-delta,
                    theta1[2]+J*xi_d/md, J*xi_e/me)
    weights = tuple(w/sum(unnormalized) for w in unnormalized)
    checked(min(weights) > 0 and sum(weights) == 1)
    shifted = linear(1, linear(weights[0], first, weights[1], second),
                     1, linear(weights[2]*md, d_now, weights[3]*me, e_now))
    checked(shifted == tuple(J*z*x/sum(unnormalized) for x in b))
    boundary += 1


inverses = 0
for n, j, k in product((3, 5, 8, 13), (-2, 0, 1, 3), (-2, 1, 3)):
    # Two two-row owner blocks and one finite row, with nonzero cross terms.
    def gentry(i, l):
        return Q(4 if i == l else (-1)**(i+l), 1 if i == l else n+abs(i-l))
    g = tuple(tuple(gentry(i, l) for l in range(5)) for i in range(5))
    owner = (0, 0, 1, 1, 2)
    g0 = tuple(tuple(g[i][l] if owner[i] == owner[l] else 0 for l in range(5))
               for i in range(5))
    h = tuple(linear(1, gr, -1, g0r) for gr, g0r in zip(g, g0))
    x, y = (j, 3, -k, 2, -1), (1, k, j, -4, 3)
    x_x = tuple(a if group == 0 else 0 for a, group in zip(x, owner))
    y_y = tuple(b if group == 1 else 0 for b, group in zip(y, owner))
    xo, yo = linear(1, x, -1, x_x), linear(1, y, -1, y_y)
    u, v = solve(g0, x_x), solve(g0, y_y)
    resid_x, resid_y = linear(1, xo, -1, mv(h, u)), linear(1, yo, -1, mv(h, v))
    checked(dot(x, solve(g, y)) == dot(u, yo) + dot(xo, v) - dot(u, mv(h, v))
            + dot(resid_x, solve(g, resid_y)))
    checked(all(resid_x[i] == 0 for i in (0, 1)) and all(resid_y[i] == 0 for i in (2, 3)))
    inverses += 1

print(json.dumps({
    "polar_bilinear_cases": polar,
    "four_source_full_regular_support_retunings": full_support,
    "two_positive_convex_retunings_to_perpendicular_planes": retunes,
    "block_inverse_identities_and_supports": inverses,
    "boundary_two_stage_retunings": boundary,
    "scope": "Finite rational identities only; not mixed-inverse error bounds, an asymptotic proof, or a sphere-code verification."
}, indent=2, sort_keys=True))
