#!/usr/bin/env python3
"""Finite checks for two-unused planar directions and the d<=6 rank census."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
import json


def require(condition):
    if not condition:
        raise ValueError("finite exact check failed")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def combine(v, s):
    return tuple(dot(column, s) for column in zip(*v))


directions = [(a,b) for a,b in product(range(-3,4), repeat=2) if gcd(a,b)==1]
plane = dict.fromkeys(("single", "opposite_pair", "independent_pair",
                       "positive_triangle", "pair_singleton", "perpendicular_pairs"), 0)
triangles, pairs = [], []
for n in range(1,6):
    for A in combinations(directions,n):
        if any(dot(x,y)>0 for x,y in combinations(A,2)):
            continue
        opposite = [(x,y) for x,y in combinations(A,2) if det(x,y)==0]
        require(all(dot(x,y)<0 for x,y in opposite))
        if n==1:
            plane["single"]+=1
        elif n==2:
            plane["opposite_pair" if opposite else "independent_pair"]+=1
            if opposite:
                pairs.append((A,(Q(1,2),Q(1,2))))
        elif n==3 and opposite:
            require(len(opposite)==1)
            x,y=opposite[0]
            z=next(z for z in A if z!=x and z!=y)
            require(dot(x,z)==dot(y,z)==0)
            plane["pair_singleton"]+=1
        elif n==3:
            x,y,z=A
            t=(det(y,z),det(z,x),det(x,y))
            require(all(w>0 for w in t) or all(w<0 for w in t))
            lam=tuple(Q(w,sum(t)) for w in t)
            require(min(lam)>0 and combine(A,lam)==(0,0))
            triangles.append((A,lam))
            plane["positive_triangle"]+=1
        elif n==4:
            require(len(opposite)==2)
            require(dot(opposite[0][0],opposite[1][0])==0)
            plane["perpendicular_pairs"]+=1
        else:
            raise ValueError("nonacute set of five sampled directions")

rates = 0
for (A, masses), scale in product(pairs+triangles,(5,12,21)):
    B=len(A)
    L=tuple(Q(scale**(i+1)) for i in range(B))
    gamma=tuple(w/l for w,l in zip(masses,L))
    H=1/sum(gamma)
    macro_masses=tuple(w*H for w in gamma)
    require(min(macro_masses)>0 and sum(macro_masses)==1)
    require(combine(A,tuple(a*b for a,b in zip(macro_masses,L)))==(0,0))
    P=tuple(l*scale for l in L)
    # Each synthetic old simplex is balanced with three disparate
    # magnitudes and a fixed positive relation, so alpha_i M_i ~ P.
    alpha = ((Q(1,2),Q(1,3),Q(1,6)),)*B
    M=tuple(tuple(p/(3*a) for a in row) for p,row in zip(P,alpha))
    for i,j in product(range(B), repeat=2):
        if i==j:
            continue
        # Sparse stress matrix: all clipped deficit is at an extreme
        # owner pair. It saturates the weighted old cross budget.
        for a,b in product(range(3), repeat=2):
            D=L[i]*L[j]/(alpha[i][a]*alpha[j][b])
            require(alpha[i][a]*alpha[j][b]*D==L[i]*L[j])
            weighted=macro_masses[j]*alpha[j][b]*D
            baseline=macro_masses[i]*alpha[i][a]*M[i][a]**2
            require(weighted/baseline==9*masses[j]/masses[i]/scale**2)
            rates+=1


def partitions(n, lower=1):
    if n==0:
        yield ()
    for i in range(lower,n+1):
        for tail in partitions(n-i,i):
            yield (i,)+tail



historical_caps = 0
for c, a, b in product((Q(0),Q(-1,4),Q(-2,3)), product(range(4),repeat=2), product(range(4),repeat=2)):
    if not any(a) or not any(b):
        continue
    G=((1,c),(c,1))
    Ga=tuple(dot(row,a) for row in G)
    Gb=tuple(dot(row,b) for row in G)
    if min(Ga)<0 or min(Gb)<0:
        continue
    rr=dot(a,Gb)
    require(rr>=0)
    for v,w in product(((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,1)),repeat=2):
        if rr+dot(v,w)>0:
            continue
        require(dot(v,w)<=0)
        # If an unused-plane dot is zero, the corresponding old regular
        # histories do not contribute to that joint score.
        if dot(v,w)==0:
            require(rr==0)
        historical_caps += 1

counts={}
routes={}
for d in range(7):
    counts[d]=0
    for s in range(d+1):
        for ranks in partitions(s):
            g=len(ranks)
            for h in range(d-s+1):
                u=d-s-h
                if g==0: route="independent"
                elif g==1: route="one_singular"
                elif h==0:
                    require(u<=2 or (d in (5,6) and u>=3 and g<=3))
                    route=f"pure_unused_{u}"
                elif u==0:
                    require(1<=h<=4)
                    route=f"spanning_regular_{h}"
                else:
                    require(d>=4 and (u<=2 or (d==6 and u==3 and g==2 and h==1)))
                    route=f"mixed_unused_{u}"
                counts[d]+=1
                routes[route]=routes.get(route,0)+1
print(json.dumps({"nonacute_sampled_planar_direction_sets":plane,
                  "harmonic_merged_cross_row_rates":rates,
                  "mixed_historical_regular_plus_unused_caps":historical_caps,
                  "rank_profiles_by_codimension":counts,
                  "rank_routes":routes,
                  "scope":"Finite sampled direction checks, finite rational rate identities, and exact rank census; not a continuum or sphere-code proof."},
                 sort_keys=True,indent=2))
