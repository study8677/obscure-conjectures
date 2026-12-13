#!/usr/bin/env python3
"""Finite abstract exact-frame tests for the simultaneous normalized budget."""
from fractions import Fraction as F
from itertools import combinations, product
import json


def require(check, *data):
    if not check:
        raise ValueError(data)


def dot(u, v):
    return sum(a*b for a,b in zip(u,v))


def matvec(G, v):
    return [dot(row,v) for row in G]


def solve(G, b):
    A=[list(map(F,row))+[F(v)] for row,v in zip(G,b)]
    for i in range(len(A)):
        j=next(j for j in range(i,len(A)) if A[j][i])
        A[i],A[j]=A[j],A[i]
        p=A[i][i]
        A[i]=[q/p for q in A[i]]
        for j in range(len(A)):
            if j != i:
                q=A[j][i]
                A[j]=[a-q*b for a,b in zip(A[j],A[i])]
    return [row[-1] for row in A]


layouts=(((0,1),(2,3,4),(5,6)), ((0,1),(2,3),(4,5),(6,)))
counts={"abstract_frames":0,"normalized_budget_cases":0,"resolvent_identity_cases":0}
colors=(F(0),F(1,5),F(1,2),F(1))
for g, N, shape, phase in product(layouts,(4,7,12),range(3),range(4)):
    groups=[next((I for I,ids in enumerate(g) if j in ids),len(g)) for j in range(8)]
    M=[N,2*N,N*N,N,2*N*N,N*N,3*N,3]
    if shape==1: M[:7]=M[:7][::-1]
    if shape==2: M[:7]=[m+N*(i%2) for i,m in enumerate(M[:7])]
    s=F(1,6*N**3)
    S=sum(m*m for m in M[:7])
    R=M[7]**2
    require(s*s*(S+R)<F(1,2), M,s)
    D=[[F(0) for _ in M] for _ in M]
    for i,j in combinations(range(len(M)),2):
        D[i][j]=D[j][i]=colors[(i+2*j+phase)%4]*M[i]*M[j]
    G=[[F(1) if i==j else (-1 if (i+j+phase)%2 else 1)*s*s*D[i][j]
        for j in range(len(M))] for i in range(len(M))]
    G0=[[v if groups[i]==groups[j] else F(0) for j,v in enumerate(row)]
        for i,row in enumerate(G)]
    E=[[x-y for x,y in zip(u,v)] for u,v in zip(G,G0)]
    ws=[]
    P=[]
    Z=[[(-1 if (i*j+phase)%2 else 1)*s*D[i][j] for j in range(len(M))]
       for i in range(len(M))]
    for ids in g:
        raw=[F(1,M[i]) for i in ids]
        ws.append([u/sum(raw) for u in raw])
        P.append(sum(w*M[i] for w,i in zip(ws[-1],ids)))
    X=[[sum(w*Z[i][j] for w,i in zip(ws[I],ids)) for j in range(len(M))]
       for I,ids in enumerate(g)]
    Dcoarse=[[sum(w*v*D[i][j] for (w,i),(v,j) in
                   product(zip(ws[I],g[I]),zip(ws[J],g[J])))
              for J in range(len(g))] for I in range(len(g))]
    counts["abstract_frames"]+=1
    for I,J in product(range(len(g)),repeat=2):
        if I==J: continue
        S_I=sum(M[i]**2 for i in g[I])
        # 1/alpha_l = |group(l)| M_l/P_L <= 3 M_l/P_L.
        F_I=sum(Dcoarse[I][L]/P[L] for L in range(len(g)) if L!=I)
        eps=(6*s*s*(S+S_I)+12*s**4*S_I*S)
        b=(2*s*s*P[I]*R+4*s**4*P[I]*S_I*R)
        x=X[I]
        ys=[X[J]]+[[w*q for q in Z[j]] for w,j in zip(ws[J],g[J])]
        for y in ys:
            q=solve(G,y)
            require(abs(dot(x,q))/P[J] <= eps*F_I+b,M,I,J,x,y)
            counts["normalized_budget_cases"]+=1
            u=solve(G0,x)
            v=solve(G0,y)
            Eu,Ev=matvec(E,u),matvec(E,v)
            require(dot(x,q)==dot(x,v)-dot(u,Ev)+dot(Eu,solve(G,Ev)),M,I,J)
            counts["resolvent_identity_cases"]+=1

# Own-space cancellation is insufficient for pairwise orthogonality
# of macros when three components exist.
p,q=(0,0,1),(0,0,2)
require(p[0]==0 and q[1]==0 and dot(p,q)>0)
print(json.dumps({"counts":counts,"groups_cardinalities":[[2,3,2],[2,2,2,1]],
                  "negative_control":"two_macros_can_share_the_third_component",
                  "scope":"Abstract rational frame coefficients and budgets only."},
                 indent=2,sort_keys=True))
