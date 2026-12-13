#!/usr/bin/env python3
"""Exact finite examples of guard support, exterior orthogonality and joint rank."""
from fractions import Fraction as Q
import json


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def combination(cols, coeffs):
    return tuple(dot(row, coeffs) for row in zip(*cols))


def rank(cols):
    a = [list(map(Q, row)) for row in zip(*cols)]
    r = 0
    for j in range(len(cols)):
        t = next((i for i in range(r,len(a)) if a[i][j]), None)
        if t is None:
            continue
        a[t], a[r] = a[r], a[t]
        for i in range(r+1,len(a)):
            s = a[i][j]/a[r][j]
            a[i] = [u-s*v for u,v in zip(a[i],a[r])]
        r += 1
    return r


def require(condition, message):
    if not condition:
        raise ValueError(message)


support, exterior, disjoint, kernels, drop = 0, 0, 0, 0, 0
for blocks in range(1,5):
    for width in range(1,5):
        for seed in range(9):
            # Guard pairs are nonorthogonal within blocks, orthogonal across blocks.
            m = 2*blocks
            d = m + blocks*width
            zero = (Q(0),)*d
            guard = []
            for g in range(blocks):
                h = Q(1+(seed+g)%5, 11+g)
                u, v = list(zero), list(zero)
                u[2*g], v[2*g], v[2*g+1] = Q(1), -h, Q(1)
                guard += [tuple(u), tuple(v)]
            require(rank(guard)==m, "guard basis")
            require(all(dot(guard[i],guard[j])<=0 for i in range(m) for j in range(i)), "guard nonacuteness")
            groups = []
            for g in range(blocks):
                w = [Q(1+(seed+3*i+g)%11, i+1) for i in range(width+1)]
                free = []
                for i in range(width):
                    f = list(zero)
                    f[m+g*width+i] = Q(1)
                    free.append(tuple(f))
                free.append(tuple(-x/w[-1] for x in combination(free,w[:-1])))
                require(combination(free,w)==zero and rank(free)==width, "free dependence")
                a = [Q(1+seed+g,2+g) if j//2==g else Q(0) for j in range(m)]
                # Distinct positive internal amplitudes, normalized by the dependence.
                amp0 = [Q(1+(2*i+seed)%7, i+1) for i in range(width+1)]
                amp = [x/dot(amp0,w) for x in amp0]
                coeffs = [tuple(-t*x for x in a) for t in amp]
                regs = [combination(guard,c) for c in coeffs]
                active = {j for j,x in enumerate(a) if x>0}
                require(combination(coeffs,w)==tuple(-x for x in a), "regular balance")
                for j in range(m):
                    require(all(dot(guard[j],r)<=0 for r in regs), "polar sign")
                    if j not in active:
                        require(all(c[j]==0 for c in coeffs), "regular support")
                        require(all(dot(guard[j],guard[k])==0 for k in active), "cross-support orthogonality")
                        support += len(regs)
                live = [tuple(u+v for u,v in zip(f,r)) for f,r in zip(free,regs)]
                joined = live+[guard[j] for j in sorted(active)]
                masses = w+[a[j] for j in sorted(active)]
                require(all(x>0 for x in masses) and combination(joined,masses)==zero, "positive joint dependence")
                require(rank(joined)==len(joined)-1, "rank-one joint dependence")
                kernels += 1
                for i in range(len(joined)):
                    reduced = joined[:i]+joined[i+1:]
                    require(rank(reduced)==len(reduced), "a dropped column destroys dependence")
                    drop += 1
                for active0,regs0,live0 in groups:
                    require(not (active0 & active), "distinct guard supports")
                    disjoint += 1
                    for x in live0:
                        for y in live:
                            require(dot(x,y)==0, "orthogonal components")
                    for j in active0:
                        for r in regs:
                            require(dot(guard[j],r)==0, "exterior guard")
                            exterior += 1
                    for j in active:
                        for r in regs0:
                            require(dot(guard[j],r)==0, "exterior guard")
                            exterior += 1
                groups.append((active,regs,live))
selection = 0
for n in range(10):
    for code in range(1 << n):
        idx = [j for j in range(n) if (code >> j) & 1]
        coeff = [Q((j+code)%11-5,j+1) if j in idx else Q(0) for j in range(n)]
        require(len(set(idx))==len(idx) and sum(coeff)==sum(coeff[j] for j in idx), "support reindex and sum")
        selection += 1
# Edge situations: a zero free live direction activating one guard,
# and a true simplex with no active guards.
edge_families = [([(Q(-2),),(Q(1),)],[Q(1),Q(2)]),
                 ([(Q(1), Q(0)), (Q(0),Q(1)), (Q(-1),Q(-1))],[Q(1)]*3)]
for pts, coeff in edge_families:
    require(not any(combination(pts,coeff)) and rank(pts)==len(pts)-1, "singleton or no guard edge family")
print(json.dumps({"excluded_coefficient_checks":support,"exterior_guard_checks":exterior,
                  "disjoint_pair_fixtures":disjoint,"guarded_kernel_fixtures":kernels,
                  "dropped_column_rank_checks":drop,"finite_mask_selections":selection,
                  "empty_or_single_guard_edge_families":len(edge_families),
                  "range":"exact rational block fixtures; not spherical or limit verification"},
                 sort_keys=True,indent=2))
