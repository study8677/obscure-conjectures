#!/usr/bin/env python3
"""Exact finite calculations for the pair/singleton retuning weights."""
from fractions import Fraction as F
from itertools import product
import json


def require(ok, *data):
    if not ok:
        raise ValueError(data)


def mul(c,v):
    return tuple(c*a for a in v)


def add(u,v):
    return tuple(a+b for a,b in zip(u,v))


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def solve(columns,rhs):
    rows=[list(map(F,row))+[F(b)] for row,b in zip(zip(*columns),rhs)]
    for k in range(len(rows)):
        i=next(i for i in range(k,len(rows)) if rows[i][k])
        rows[k],rows[i]=rows[i],rows[k]
        c=rows[k][k]
        rows[k]=[a/c for a in rows[k]]
        for i,row in enumerate(rows):
            if i!=k:
                rows[i]=[a-row[k]*b for a,b in zip(row,rows[k])]
    return tuple(row[-1] for row in rows)


counts={"retune_cases":0,"paired_positive_weights":0,"exact_projection_cancellations":0}
for N,case in product((3,5,8,13,21),range(5)):
    epsi=F(1,N)
    L=F(N)
    M0,M1,MS=((N*N,N*N,N),(N**3,N*N,2*N),
              (N*N,N**3,N**3),(N*N,N**4,N),
              (3*N**3,N*N,N*N))[case]
    A=(F(1),epsi,F(0))
    B=(epsi,F(0),F(1))
    E=(F(0),F(1),epsi)
    U=add(mul(-L,B),mul(L*epsi,add(A,E)))
    a0=add(U,mul(M0,A))
    a1=add(U,mul(-M1,A))
    S=mul(MS,B)
    alpha0,alpha1=F(M1,M0+M1),F(M0,M0+M1)
    require(add(mul(alpha0,a0),mul(alpha1,a1))==U,N,case)
    eta,xi,kappa=solve((A,B,mul(-1,E)),mul(F(-1,L),U))
    t=L*eta/(M0+M1)
    alpha0p,alpha1p=alpha0+t,alpha1-t
    require(xi>0 and alpha0p>0 and alpha1p>0,N,case)
    tau=L*xi/MS
    lam=1/(1+tau)
    mu=lam*tau
    th0,th1=lam*alpha0p,lam*alpha1p
    require(th0+th1+mu==1 and min(th0,th1,mu)>0,N,case)
    require(mu*MS == lam*L*xi,N,case)
    require(add(add(mul(th0,a0),mul(th1,a1)),mul(mu,S))==mul(lam*L*kappa,E),N,case)
    counts["exact_projection_cancellations"]+=1
    MB0,MB1=N**3,N*N
    b0,b1=mul(MB0,E),add(mul(-MB1,E),mul(epsi,A))
    beta0,beta1=F(MB1,MB0+MB1),F(MB0,MB0+MB1)
    p=add(mul(beta0,b0),mul(beta1,b1))
    delta=-dot(p,E)/dot(add(b0,mul(-1,b1)),E)
    v=add(mul(beta0+delta,b0),mul(beta1-delta,b1))
    require(beta0+delta>0 and beta1-delta>0 and dot(v,E)==0,N,case)
    require(dot(add(add(mul(th0,a0),mul(th1,a1)),mul(mu,S)),v)==0,N,case)
    counts["retune_cases"]+=1
    counts["paired_positive_weights"]+=1
    counts["exact_projection_cancellations"]+=1

# If the first mean is pointing in the same direction as the singleton,
# this coordinate solve would ask for a negative singleton coefficient.
require(solve(((1,0,0),(0,0,1),(0,-1,0)),(0,0,-1))[1]==-1)
print(json.dumps({"counts":counts,
                  "negative_control":"same_ray_cancellation_demands_a_negative_weight",
                  "scope":"Finite rational three-coordinate retunings, not sphere-code sequences."},
                 sort_keys=True,indent=2))
