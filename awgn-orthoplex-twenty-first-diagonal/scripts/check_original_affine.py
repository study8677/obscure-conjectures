#!/usr/bin/env python3
"""Exact finite fixtures for original weights, initial centering and guard splitting."""
from fractions import Fraction as Q
import json


def dot(a,b):
    return sum(q*r for q,r in zip(a,b))


def scale(c,x):
    return tuple(c*y for y in x)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def combo(c,X):
    return tuple(dot(c,row) for row in zip(*X))


def solve_cols(X,y):
    a=[list(row)+[z] for row,z in zip(zip(*X),y)]
    for j in range(len(X)):
        k=next(k for k in range(j,len(X)) if a[k][j])
        a[j],a[k]=a[k],a[j]
        v=a[j][j]
        a[j]=[t/v for t in a[j]]
        for k in range(len(X)):
            if k!=j:
                c=a[k][j]
                a[k]=[u-c*v for u,v in zip(a[k],a[j])]
    return tuple(row[-1] for row in a)


def require(p,msg):
    if not p:
        raise ValueError(msg)


V0=[(Q(1),Q(0),Q(0)),(Q(0),Q(1),Q(0)),(Q(-3,5),Q(-4,5),Q(0))]
q=[Q(3,12),Q(4,12),Q(5,12)]
require(not any(combo(q,V0)) and max(q)<=Q(1,2) and sum(q)==1,"limiting block dependence")
affine, axes, balanced, owner, split, exterior = [0]*6
for seed in range(19):
    for t in [17,19,37,71,149,307,1021]:
        V=[add(z,(Q((seed+5*i)%11-5,t*t),Q((seed+3*i)%7-3,t*t),Q(seed%7-3+i,t)))
           for i,z in enumerate(V0)]
        E=[sub(z,V[0]) for z in V[1:]]
        g=[[dot(x,y) for y in E] for x in E]
        c=solve_cols(list(zip(*g)),[dot(x,V[0]) for x in E])
        w=(1+sum(c),)+tuple(-x for x in c)
        X=combo(w,V)
        require(sum(w)==1 and all(x>=Q(1,12) for x in w) and max(w)**2<=Q(1,4),"affine floor and product")
        for r in range(2):
            u=[Q(2 if r==0 else -1),Q(-3 if r==0 else 1)]
            signed=(-sum(u),)+tuple(u)
            W=combo(u,E)
            require(sum(signed)==0 and combo(signed,V)==W and dot(X,W)==0
                    and all(abs(a)<=36*b for a,b in zip(signed,w)),"signed domination and centroid orthogonality")
            axes+=1
        affine+=1
        L=[Q(t*(1+seed%3)),Q(t*t*(1+seed%5)),Q(t**3)]
        ell=q
        J=1/sum(a/l for a,l in zip(ell,L))
        lam=[J*a/l for a,l in zip(ell,L)]
        P=[scale(l,add(z,(Q(seed%5-3,t),Q(2*i-1,t*t),Q(i+seed%3-1,t))))
           for i,(l,z) in enumerate(zip(L,V0))]
        X0=combo(lam,P)
        Theta=[[Q(int(i==j))-lam[j] for i in range(3)] for j in [1,2]]
        W=[scale(1/J,combo([a*x for a,x in zip(lam,row)],P)) for row in Theta]+[(Q(0),Q(0),Q(1))]
        v=solve_cols(W,scale(-1/J,X0))
        gamma=[l*(1+sum(v[j]*Theta[j][i] for j in range(2))) for i,l in enumerate(lam)]
        X1=combo(gamma,P)
        require(sum(gamma)==1 and all(a/2<b<2*a for a,b in zip(lam,gamma))
                and X1==(Q(0),Q(0),-J*v[2]),"initial exact balancing")
        balanced+=1
        for i in range(3):
            D=[L[i]*L[j]*Q((seed+2*i+j)%7,7) for j in range(3)]
            require(dot(gamma,D)<=4*gamma[i]*L[i]**2/ell[i],"initial owner bound")
            owner+=1
        D=[(Q(1),Q(0),Q(0),Q(0)),(Q(-1,3),Q(1),Q(0),Q(0))]
        C=[(Q(-1-seed%5),Q(-3)),(Q(-2),Q(-2-seed%4))]
        free=[(Q(0),Q(0),Q(t),Q(0)),(Q(0),Q(0),Q(-t),Q(1))]
        reg=[combo(co,D) for co in C]
        Y=[add(f,w) for f,w in zip(free,reg)]
        require(all(dot(y,g)<=0 for y in Y for g in D) and dot(Y[0],Y[1])<=0
                and all(dot(z,g)==0 for z in free for g in D)
                and dot(reg[0],reg[1])>=0 and dot(free[0],free[1])<=0,"guard/free signs")
        split+=1
        D0=[(Q(1),Q(0),Q(0),Q(0)),(Q(0),Q(1),Q(0),Q(0))]
        R=[scale(-Q(t),D0[0]),scale(-Q(seed+1),D0[1])]
        F=[(Q(0),Q(0),Q(2),Q(0)),(Q(0),Q(0),Q(0),Q(3))]
        require(dot(F[0],F[1])==0 and dot(R[0],R[1])==0 and dot(add(R[0],F[0]),add(R[1],F[1]))==0,
                "exterior components")
        exterior+=1
print(json.dumps({"affine_positive_weight_fixtures":affine,"signed_axis_certificates":axes,
                  "initial_balanced_simplexes":balanced,"initial_owner_budget_checks":owner,
                  "guard_free_sign_checks":split,"orthogonal_exterior_checks":exterior,
                  "range":"exact rational finite-time examples; no proof of limit or full stage construction"},
                 sort_keys=True,indent=2))
