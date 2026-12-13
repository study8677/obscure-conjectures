#!/usr/bin/env python3
"""Rational checks for complement construction, partitions, and cross-deficits."""
from fractions import Fraction as Q
import json


def require(ok, label):
    if not ok:
        raise ValueError(label)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def solve(a,b):
    n = len(b)
    r = [list(row)+[v] for row,v in zip(a,b)]
    for j in range(n):
        k = next(i for i in range(j,n) if r[i][j])
        r[j],r[k]=r[k],r[j]
        q=r[j][j]
        r[j]=[x/q for x in r[j]]
        for i in range(n):
            if i!=j:
                r[i]=[a-r[i][j]*b for a,b in zip(r[i],r[j])]
    return [row[-1] for row in r]


def mix(w,p):
    return tuple(dot(w,row) for row in zip(*p))


complement=orthogonality=histories=cross=0
for d in range(1,10):
    for m in range(d+1):
        for seed in range(9):
            A = [tuple(Q(int(i==j)) if j<=i else Q((seed+3*i+5*j)%9-4,1+i+j)
                       for j in range(d)) for i in range(m)]
            G = list(A)
            W = []
            for j in range(d):
                e = tuple(Q(int(j==k)) for k in range(d))
                c=solve([[dot(a,b) for b in G] for a in G],[dot(a,e) for a in G])
                r=tuple(a-b for a,b in zip(e,mix(c,G))) if G else e
                if any(r):
                    require(dot(r,r)>0,"nonzero complement column")
                    for x in G:
                        require(dot(r,x)==0,"exact complement orthogonality")
                        orthogonality += 1
                    W.append(r)
                    G.append(r)
            require(len(W)==d-m,"exact complement dimension")
            complement += 1
for n in range(2,19):
    for seed in range(27):
        owner = [(i+seed)%5 for i in range(n)]
        merge = [(2*k+seed)%3 for k in range(5)]
        merge2 = [(3*k+seed//2)%2 for k in range(3)]
        for g in set(owner):
            H = [i for i,o in enumerate(owner) if o==g and (i*seed+i)%4!=1]
            cur = merge2[merge[g]]
            require(all(merge2[merge[owner[i]]]==cur for i in H),"historical support stays enclosed")
            require(all(i not in H for i in range(n) if merge2[merge[owner[i]]]!=cur),
                    "exterior current support is disjoint from history")
            histories += 1
for seed in range(23):
    for t in [8,13,29,61,127,1009]:
        L,Ql = Q(t*(seed+1)),Q(t*t*(seed+2))
        eps0 = Q(1+seed%3,4*t)
        P = [(L,2*L,Q(0)),(L,-2*L,Q(0)),
             (-Ql*(1-eps0),Q(0),2*Ql),(-Ql*(1-eps0),Q(0),-2*Ql)]
        b = [Q(seed+1,seed+3),Q(2,seed+3),Q(1,3),Q(2,3)]
        K = Q(2)
        dd = [[Q(0) if i==j else K-dot(p,q) for j,q in enumerate(P)] for i,p in enumerate(P)]
        require(all(v>=0 for row in dd for v in row),"nonnegative original deficit table")
        X,Y=mix(b[:2],P[:2]),mix(b[2:],P[2:])
        raw=dot(X,Y)
        D=sum(b[i]*b[j]*dd[i][j] for i in [0,1] for j in [2,3])
        require(D==K-raw,"masked cross-deficit identity")
        local=-L*Ql
        eps=eps0/(1-eps0)
        require(abs(raw-local)<=eps*D and 2*eps<=1,"legitimate relative comparison")
        require(D<=2*(K+1)*L*Ql,"coarse child product bound")
        cross += 1
print(json.dumps({"complement_families":complement,"exact_orthogonal_pair_checks":orthogonality,
                  "coarsened_history_checks":histories,"actual_cross_deficit_fixtures":cross,
                  "range":"exact rational finite-time fixtures; do not check spherical limit or stage progress"},
                 sort_keys=True,indent=2))
