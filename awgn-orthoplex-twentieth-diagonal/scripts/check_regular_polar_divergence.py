#!/usr/bin/env python3
"""Finite exact checks for the orthogonality restriction in a regular polar."""
from fractions import Fraction as F
from itertools import combinations, product
import json


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def inverse(A):
    n=len(A)
    rows=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        p=next(j for j in range(i,n) if rows[j][i])
        rows[p],rows[i]=rows[i],rows[p]
        q=rows[i][i]
        rows[i]=[a/q for a in rows[i]]
        for j in range(n):
            if j != i:
                q=rows[j][i]
                rows[j]=[a-q*b for a,b in zip(rows[j],rows[i])]
    return [v[n:] for v in rows]


def score(x, Ginv, y):
    return sum(a*m*b for a,row in zip(x,Ginv) for m,b in zip(row,y))


counts={"gram_matrices":0,"polar_pair_scores":0,"candidate_overdimension_sets":0}
for h, pattern, denom in product(range(1,6),range(4),(7,13,29)):
    weights=[[F(0) for _ in range(h)] for _ in range(h)]
    for i,j in combinations(range(h),2):
        if ((i+2*j+pattern) % (pattern+2)) != 0:
            weights[i][j]=weights[j][i]=F(1+(i+j)%3,denom)
    G=[[1+sum(weights[i]) if i==j else -weights[i][j] for j in range(h)]
       for i in range(h)]
    Ginv=inverse(G)
    require(all(v >= 0 for row in Ginv for v in row),G)
    require(all(sum(a*b for a,b in zip(row,col))==F(i==j)
                for i,row in enumerate(G) for j,col in enumerate(zip(*Ginv))),G)
    polar=[tuple(-int(i in S) for i in range(h))
           for n in (1,2) for S in combinations(range(h),n)]
    K={}
    for i,x in enumerate(polar):
        for j,y in enumerate(polar):
            K[i,j]=score(x,Ginv,y)
            require(K[i,j]>=0,G,x,y)
            counts["polar_pair_scores"]+=1
    for S in combinations(range(len(polar)),h+1):
        require(any(K[i,j]>0 for i,j in combinations(S,2)),G,S)
        counts["candidate_overdimension_sets"]+=1
    counts["gram_matrices"]+=1

# The weakly acute polar conclusion can fail for independent normals
# whose Gram matrix has a positive off-diagonal entry.
bad=inverse(((1,F(1,2)),(F(1,2),1)))
require(score((-1,0),bad,(0,-1))==F(-2,3))
print(json.dumps({"counts":counts,"dimensions":[1,5],
                  "negative_control":"positive_normal_dot_can_make_polar_dot_negative",
                  "scope":"Exact rational Gram matrices and finite polar coordinates only."},
                 sort_keys=True,indent=2))
