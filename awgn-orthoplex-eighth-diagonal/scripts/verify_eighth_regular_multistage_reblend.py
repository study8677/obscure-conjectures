#!/usr/bin/env python3
"""Fraction fixtures for signed physical reblends, not a proof of the eighth diagonal."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def lin(rows, weights):
    return tuple(sum(a*x for a, x in zip(weights, col, strict=True))
                 for col in zip(*rows, strict=True))


def solve(matrix, rhs):
    m = [list(row) + [value] for row, value in zip(matrix, rhs, strict=True)]
    for j in range(len(m)):
        pivot = next(i for i in range(j, len(m)) if m[i][j])
        m[j], m[pivot] = m[pivot], m[j]
        inv = 1/m[j][j]
        m[j] = [x*inv for x in m[j]]
        for i, row in enumerate(m):
            if i != j:
                x = row[j]
                m[i] = [u-x*v for u,v in zip(row,m[j],strict=True)]
    return [row[-1] for row in m]


records = []
for a, b, den, tilt_sign in product((3,4), (1,2), (5,11,23,47,101), (-1,1)):
    if a+b not in (4,5):
        continue
    e = F(1,den)
    q, g, s = e**2, e**5, e**9
    # Ambient R^5, moving codimension-one frame. a-1 previously active probes.
    basis = [tuple(F(int(j==i)) for j in range(5)) for i in range(5)]
    W = (tilt_sign*e, F(0), F(0), F(0), F(1))

    def lift(v):
        return tuple(v[:4]) + (-tilt_sign*e*v[0],)

    active = a-1
    alpha = [F(1,a)]*a
    z = [(j+1)*e**(3+j) for j in range(b)]
    x = [-F(j+1) for j in range(b)]
    u = tuple(sum(x[j]*basis[active+j][l] for j in range(b))/q
              + (e/q if l==active+b and active+b<4 else 0) for l in range(5))
    # Each row i>0 gives one prior direction, one large opposite atom carries the macro.
    A_tail = [tuple(v/g for v in lift(basis[j])) for j in range(active)]
    A0 = tuple(a*v-sum(row[l] for row in A_tail) for l,v in enumerate(lift(u)))
    A = [A0]+A_tail
    B = [tuple(v/zj for v in lift(basis[active+j])) for j,zj in enumerate(z)]
    D = [tuple(g if i==j+1 else F(0) for i in range(a)) for j in range(active)]
    C = [lin(A,row) for row in D] + [tuple(zj*v for v in bj) for zj,bj in zip(z,B,strict=True)]
    head = basis[:active+b]
    P = lin(A,alpha)
    assert all(dot(W,row)==0 for row in [*A,*B,P])
    coeff = solve([[dot(probe,row) for row in C] for probe in head],[-q*dot(probe,P) for probe in head])
    new_a = [ai + sum(coeff[j]*D[j][i] for j in range(active))/q for i,ai in enumerate(alpha)]
    beta = [coeff[active+j]*zj/q for j,zj in enumerate(z)]
    assert all(ai/2<=ap<=2*ai and ap>0 for ai,ap in zip(alpha,new_a,strict=True))
    assert all(beta[j]>0 and q*beta[j]/z[j]==-x[j] for j in range(b))
    raw = new_a+beta
    total = sum(raw)
    theta = [v/total for v in raw]
    assert sum(theta)==1 and (1+sum(beta))/2<=total<=2*(1+sum(beta))
    U = lin(A+B,theta)
    assert all(dot(probe,U)==0 for probe in head) and dot(W,U)==0
    assert tuple(q*total*v for v in U)==tuple(q*v for v in lin(A+B,raw))
    if active+b==4:
        assert all(v==0 for v in U)
    else:
        assert q*total*U[active+b]==e and U[active+b]>0
    for j in range(b):
        assert ((s/z[j])**2*(s*total*q))/(q*beta[j]/z[j])==s**3*(1/z[j])/(beta[j]/total)
    records.append((a,b,den,tilt_sign,*map(str,theta),*map(str,U)))
print(json.dumps({"fixtures":len(records),"certificate_sha256":sha256(
    json.dumps(records,separators=(",",":")).encode()).hexdigest()},sort_keys=True))
