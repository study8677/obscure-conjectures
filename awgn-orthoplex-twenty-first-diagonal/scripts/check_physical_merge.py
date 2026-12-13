#!/usr/bin/env python3
"""Rational end-to-end fixtures: physical weights, inherited/new pivots and budgets."""
from fractions import Fraction as Q
import json


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def mix(weights, points):
    return tuple(dot(weights,k) for k in zip(*points))


def solve(cols, rhs):
    rows = [list(r)+[b] for r,b in zip(zip(*cols),rhs)]
    n = len(rhs)
    for j in range(n):
        k = next(i for i in range(j,n) if rows[i][j])
        rows[j], rows[k] = rows[k], rows[j]
        u = rows[j][j]
        rows[j] = [a/u for a in rows[j]]
        for i,r in enumerate(rows):
            if i!=j:
                rows[i] = [a-r[j]*b for a,b in zip(r,rows[j])]
    return [r[-1] for r in rows]


def require(ok, kind):
    if not ok:
        raise ValueError(kind)


physical, inherited, centered, row, post_rows = 0,0,0,0,0
for seed in range(31):
    for t in [16,19,37,79,163,251,1021]:
        own = [0,0,0,1,1,1]
        b = [Q(1,3)]*6
        L = [Q((1+seed%3)*t), Q((1+seed%5)*t*t)]
        H = [L[0]*t,L[1]*t*t]
        ell = [Q(seed+1,5)]*2
        J = 1/sum(e/l for e,l in zip(ell,L))
        lam = [J*e/l for e,l in zip(ell,L)]
        # Two unequal-rate children with finite perturbations in both
        # newly centered and inherited directions.
        u = [(Q(1,t),Q(0),1+Q(seed%4,t*t),Q(seed%4-1,3*t)),
             (Q(0),Q(-1,t),Q(-1),Q(1-seed%3,2*t))]
        axes = [(Q(1),Q(0),Q(seed%5,t),Q(-1,t)),
                (Q(0),Q(1),Q(1,t),Q(seed%4,t))]
        points = []
        for c in [0,1]:
            for offset in [1,-1,0]:
                points.append(tuple(L[c]*x+Q(3*offset,2)*H[c]*y for x,y in zip(u[c],axes[c])))
        w = [lam[c]*z for c,z in zip(own,b)]
        raw = mix(w,points)
        require(sum(w)==1 and raw==mix(lam,[tuple(L[j]*z for z in u[j]) for j in [0,1]]), "physical harmonic blend")
        old = [[Q(z)*J/(lam[j]*H[j]) if c==j else Q(0)
                 for c,z in zip(own,[1,-1,0,1,-1,0])] for j in [0,1]]
        new = [Q(int(c==1))-lam[1] for c in own]
        theta = old+[new,[Q(0)]*6]
        slack = (Q(0),Q(0),Q(0),Q(1))
        cols = [tuple(x/J for x in mix([p*z for p,z in zip(w,row)],points)) for row in theta[:3]]+[slack]
        require(all(dot(w,v)==0 for v in theta), "zero-mass physical columns")
        require(cols[0]==axes[0] and cols[1]==axes[1], "exact inherited normalization")
        inherited += 2
        require(cols[2]==tuple(lam[1]*(L[1]*z-y)/J for z,y in zip(u[1],raw)), "centered normalization")
        centered += 1
        a = solve(cols,[-z/J for z in raw])
        v = [p*(1+sum(x*z[i] for x,z in zip(a,theta))) for i,p in enumerate(w)]
        final = mix(v,points)
        require(sum(v)==1 and all(p/2<z<2*p for p,z in zip(w,v)), "retune positivity and normalization")
        require(final==tuple(-J*a[3]*x for x in slack), "exact physical slack identity")
        physical += 1
        for i in range(6):
            M = 3*L[own[i]]
            deficit = [Q((seed+7*(i+1)*(k+1))%13,13)*L[own[i]]*L[own[k]] for k in range(6)]
            child = [sum(b[k]*deficit[k] for k in range(6) if own[k]==j) for j in [0,1]]
            require(dot(w,deficit)==dot(lam,child), "whole-child row splitting")
            require(dot(w,deficit)<=2*w[i]*M*M,"pre-retune row budget")
            row += 1
            require(dot(v,deficit)<=8*v[i]*M*M, "post-retune budget")
            post_rows += 1
thresholds, cube = 0, 0
for offset in range(19):
    prev = -1
    for n in range(35):
        # Large spikes separated by exact zero values. The chosen
        # prefix must satisfy increasing time and the current threshold.
        stride = 2 + offset
        j = prev+1
        while not (j%stride==0 and j*j+offset>n**3):
            j += 1
        require(j>prev and j*j+offset>n**3, "strict threshold witnesses")
        prev = j
        thresholds += 1
for seed in range(23):
    C = Q(1+seed,3)
    A = C+1
    for t in range(20):
        x = C*Q((13*t+seed)%37-18,18)
        z = x/A
        require(-1<=z<=1 and A*z==x, "bounded-cube normalization")
        cube += 1
print(json.dumps({"physical_merge_fixtures":physical,"exact_inherited_normalizations":inherited,
                  "exact_centered_normalizations":centered,"whole_child_row_checks":row,
                  "retuned_row_checks":post_rows,"strict_threshold_witness_prefixes":thresholds,
                  "bounded_cube_normalizations":cube,
                  "range":"exact rational finite time; points are fixture vectors, not unit-sphere assertions"},
                 sort_keys=True,indent=2))
