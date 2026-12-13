#!/usr/bin/env python3
"""Finite rational checks for the singular-simplex and regular-label induction."""
from fractions import Fraction as F
from itertools import product
import json


def check(value):
    if not value:
        raise ValueError("exact check failed")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mix(vectors, coefficients):
    return tuple(dot(coordinates, coefficients) for coordinates in zip(*vectors))


def solve(cols, rhs):
    mat = [list(row)+[b] for row, b in zip(zip(*cols), rhs)]
    for k in range(len(mat)):
        j = next(j for j in range(k,len(mat)) if mat[j][k])
        mat[k], mat[j] = mat[j], mat[k]
        p = mat[k][k]
        mat[k] = [x/p for x in mat[k]]
        for j in range(len(mat)):
            if j != k:
                c = mat[j][k]
                mat[j] = [x-c*y for x,y in zip(mat[j], mat[k])]
    return tuple(row[-1] for row in mat)


separator_cases = 0
for n in (2,3,4):
    for mask in product((0,1), repeat=n-1):
        # Path-connected Gram blocks, with nonpositive cross terms.
        def gram(i, j):
            if i == j:
                return F(2)
            return -F(1,3) if abs(i-j)==1 and mask[min(i,j)] else F(0)
        for a in product((0,1,2), repeat=n):
            if not any(a) or any(sum(a[i]*gram(i,j) for i in range(n))<0 for j in range(n)):
                continue
            check(all(gram(i,j)==0 for i,j in product(range(n),repeat=2) if a[i] and not a[j]))
            separator_cases += 1

retunes = 0
for h, r, n, stage in product((1,2,3), (2,3), (5,8,13,21), (0,1)):
    size = h+r
    basis = tuple(tuple(F(i==j) for j in range(size)) for i in range(size))
    # Keep regular reference columns exact and the simplex scales unequal.
    regular = basis[h:]
    refs = basis[:h] + (mix(basis[:h], (-1,)*h),)
    active = tuple(range(stage))
    new = tuple(range(stage, min(stage+1+(n%2),r)))
    rest = tuple(j for j in range(r) if j not in active+new)
    M = tuple(F(n**(2+(i%3))) for i in range(h+1))
    R = tuple(F(n**(1+(j%3))) for j in range(r))
    unscaled = tuple(1/x for x in M)
    simplex = tuple(x/sum(unscaled) for x in unscaled)
    gamma = simplex if not active else tuple(F(1,2)*x for x in simplex)
    old_regular = F(1,2) if active else F(0)
    J = F(n)
    target = tuple(-J*(1+j) if j in new else J/n if j in rest else F(0)
                   for j in range(r))
    need = mix(regular,target)
    active_site = mix((regular[0],),(R[0],))
    # Build all simplex members with the same small drift, so their
    # conditioned average is exactly drift despite the large scales.
    drift = mix((need,active_site),(1/sum(gamma),-old_regular/sum(gamma)))
    u = tuple(mix((v,drift),(m,1)) for v,m in zip(refs,M))
    mean = mix(u,simplex)
    check(mean==drift)
    p_s = dot(gamma,M)
    cols = tuple(mix((u[i],mean),(gamma[i]/p_s,-gamma[i]/p_s)) for i in range(h))
    cols += tuple(regular[j] for j in active+new)
    cols += tuple(mix((regular[j],),(-1,)) for j in rest)
    z = solve(cols, tuple(-v/J for v in need))
    eta = z[:h]+(F(0),)
    eta_bar = dot(eta,simplex)
    w_s = tuple(w+J/p_s*w*(q-eta_bar) for w,q in zip(gamma,eta))
    check(sum(w_s)==sum(gamma))
    w_r = tuple((old_regular if j in active else F(0)) + J*z[h+i]/R[j]
                for i,j in enumerate(active+new))
    w = w_s+w_r
    norm = sum(w)
    check(all(x>0 for x in w) and sum(x/norm for x in w)==1)
    sites = u+tuple(mix((regular[j],),(R[j],)) for j in active+new)
    macro = mix(sites,tuple(x/norm for x in w))
    expected = mix(tuple(regular[j] for j in rest),tuple(J*z[h+len(active+new)+i]/norm for i in range(len(rest)))) if rest else (F(0),)*size
    check(macro==expected)
    retunes += 1

print(json.dumps({"orthogonal_support_separation_cases": separator_cases,
                  "positive_simplex_retunings": retunes,
                  "scope": "Finite rational Gram separation and exact affine retuning only; no asymptotic or sphere-code claims."},
                 sort_keys=True,indent=2))
