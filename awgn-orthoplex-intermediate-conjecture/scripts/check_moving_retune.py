#!/usr/bin/env python3
"""Exact finite fixtures for general-basis retuning and harmonic mixing."""
from fractions import Fraction as Q
import json


def solve(matrix, rhs):
    n = len(rhs)
    a = [list(map(Q, row)) + [Q(rhs[i])] for i, row in enumerate(matrix)]
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[j], a[k] = a[k], a[j]
        q = a[j][j]
        a[j] = [x / q for x in a[j]]
        for k in range(n):
            if k != j:
                q = a[k][j]
                a[k] = [x - q * y for x, y in zip(a[k], a[j])]
    return [row[-1] for row in a]


def multiply(matrix, x):
    return [sum(y * z for y, z in zip(row, x)) for row in matrix]


tails = [8, 17, 31, 67, 131, 257, 1021, 4099]
moving, retunes, harmonic, centered = 0, 0, 0, 0
for n in range(1, 7):
    for seed in range(13):
        for t in tails:
            # Noncanonical lower-triangular limit with perturbed off-diagonals.
            base = [[Q((i + 2) * (-1) ** (seed + i)) if i == j else
                     Q((seed + 2*i + 3*j) % 7 - 3) if j < i else Q(0)
                     for j in range(n)] for i in range(n)]
            perturbation = [[Q((seed + 5*i + 7*j) % 9 - 4, 7*t*t)
                             for j in range(n)] for i in range(n)]
            mat = [[x + y for x,y in zip(row, diff)] for row,diff in zip(base,perturbation)]
            target = [Q((seed + 5*i) % 11 - 5, t*(1+i)) for i in range(n)]
            if not multiply(mat, solve(mat,target)) == target:
                raise ValueError("moving ambient basis residual")
            moving += 1
for seed in range(23):
    for t in tails:
        w = [Q(1,4),Q(1,4),Q(1,2)]
        raw = [Q(seed%7-3,t*t), Q(seed%11-5,t)]
        pivot = [Q(2*(-1)**seed) + Q(seed%5-2,t), Q(seed%17-8,3)+Q(1,t*t)]
        points = [[r+2*p for r,p in zip(raw,pivot)],
                  [r-2*p for r,p in zip(raw,pivot)], raw]
        theta = [[Q(1),Q(-1),Q(0)], [Q(0)]*3]
        slack = [[Q(0),Q(1)], [Q(0),Q(-1)]]
        # First column has both a physical pivot and slack; the second is pure slack.
        cols = [[a+b for a,b in zip(pivot,slack[0])],slack[1]]
        x = solve(list(zip(*cols)),[-r for r in raw])
        new = [wi*(1+sum(xj*th[i] for xj,th in zip(x,theta))) for i,wi in enumerate(w)]
        moved = multiply(list(zip(*points)),new)
        neg_slack = multiply(list(zip(*slack)),[-a for a in x])
        if not (sum(new) == sum(w) and moved == neg_slack and moved[0] == 0
                and all(wi/2 < z < 2*wi for wi,z in zip(w,new))):
            raise ValueError("retuning mass, comparability, or slack")
        retunes += 1
for n in range(1,8):
    for seed in range(11):
        for t in tails:
            ell = [Q(1+(seed+3*i)%13, i+2) for i in range(n)]
            length = [Q((1+seed+i)*t**(1+(seed+i)%4), 1+i) for i in range(n)]
            J = 1/sum(e/L for e,L in zip(ell,length))
            lam = [J*e/L for e,L in zip(ell,length)]
            if not (sum(lam)==1 and all(a>0 and a*L==J*e for a,L,e in zip(lam,length,ell))
                    and min(length) <= J*sum(ell) <= max(length)):
                raise ValueError("harmonic normalization or unequal child lengths")
            harmonic += 1
            q = [Q((seed+5*i)%11-5, n+i) for i in range(n-1)]
            q.append(-sum(e*v for e,v in zip(ell,q)) / ell[-1])
            u = [v + Q((i+3*seed)%9-4, t*t+i) for i,v in enumerate(q)]
            x = [L*v for L,v in zip(length,u)]
            blend = sum(a*v for a,v in zip(lam,x))
            if blend/J != sum(e*(v-w) for e,v,w in zip(ell,u,q)):
                raise ValueError("scaled harmonic blend does not center")
            for e,a,v,z in zip(ell,lam,u,x):
                if a*(z-blend)/J != e*v - a*(blend/J):
                    raise ValueError("scaled centered pivot identity")
                centered += 1
masked = 0
for m in range(1,8):
    for seed in range(21):
        owner = [j for j in range(m) for _ in range(1+(j+3*seed)%5)]
        internal = [Q(1+(i+seed)%7) for i in range(len(owner))]
        childtotals = [sum(w for w,j in zip(internal,owner) if j==k) for k in range(m)]
        b = [w/childtotals[j] for w,j in zip(internal,owner)]
        lam0 = [Q(1+(11*seed+i)%37, i+1) for i in range(m)]
        lam = [w/sum(lam0) for w in lam0]
        w = [lam[j]*a for j,a in zip(owner,b)]
        v = [Q((13*i+seed)%17-8,i+2) for i in range(len(owner))]
        xs = [sum(a*x for k,a,x in zip(owner,b,v) if k==j) for j in range(m)]
        x0 = sum(a*x for a,x in zip(w,v))
        if not (sum(w)==1 and x0 == sum(a*x for a,x in zip(lam,xs))):
            raise ValueError("mask failed to assemble blend")
        for j in range(m):
            theta = [int(j==k)-lam[j] for k in owner]
            p = [a*z for a,z in zip(w,theta)]
            if not (all(-1<=z<=1 for z in theta) and sum(p)==0
                    and sum(a*x for a,x in zip(p,v))==lam[j]*(xs[j]-x0)):
                raise ValueError("mask failed to assemble physical centered pivot")
            masked += 1
print(json.dumps({"ambient_basis_fixtures":moving,"retune_fixtures":retunes,
                  "unequal_rate_harmonic_fixtures":harmonic,"centered_pivot_identities":centered,"masked_child_pivots":masked,
                  "range": "sampled rational times only; no geometric frame instantiation or limits verified"},
                 sort_keys=True, indent=2))
