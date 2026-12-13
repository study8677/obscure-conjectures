#!/usr/bin/env python3
"""Exact synthetic checks of affine deficit, local-score and frame bridges."""
from fractions import Fraction as Q
from itertools import combinations, product
import json


def require(ok):
    if not ok:
        raise ValueError("weighted frame fixture failed")


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def blend(xs,w):
    return tuple(dot(x,w) for x in zip(*xs))


def pairweighted(S,a,b):
    return sum(x*dot(row,b) for row,x in zip(S,a))


signed_cases=0
for top,rho,phase,left_zero,right_zero in product(
        (Q(0),Q(5),Q(-17,3)), (Q(1,11),Q(1),Q(10**20)), range(5),
        (False,True),(False,True)):
    a=(Q(1,9),Q(2,9),Q(2,3))
    b=(Q(1,2),Q(1,8),Q(3,8))
    p=(Q(3,4),Q(2,3))
    phases=((0,1,-1),(1,0,-1),(-1,1,0))
    x=tuple(t*min(a)*p[0] for t in phases[phase%3]) if left_zero else tuple(w*p[0] for w in a)
    y=tuple(t*min(b)*p[1] for t in phases[(phase+1)%3]) if right_zero else tuple(w*p[1] for w in b)
    S=tuple(tuple(top-rho*((i+3*j+phase)%7) for j in range(3)) for i in range(3))
    A=tuple(tuple(Q(i==j) for j in range(3)) for i in range(3))
    B=tuple(zip(*S))
    require(pairweighted(S,a,b)==dot(blend(A,a),blend(B,b))<=top)
    D=tuple(tuple(top-q for q in row) for row in S)
    require(pairweighted(D,a,b)==top-pairweighted(S,a,b))
    require(pairweighted(S,x,y)==dot(blend(A,x),blend(B,y)))
    if sum(x)==0 or sum(y)==0:
        require(pairweighted(S,x,y)==-pairweighted(D,x,y))
        require(abs(pairweighted(S,x,y))<=p[0]*p[1]*pairweighted(D,a,b))
        signed_cases += 1
require(pairweighted(((Q(3),),),(Q(1),),(Q(1),))==3)  # no cancellation of a constant cap

local_cases=0
for cap,e,cost,phase in product((Q(0),Q(1),Q(3)), (Q(0),Q(1,8),Q(1,4)),
                                (Q(0),Q(1,16),Q(1,4)), range(8)):
    w=(Q(1,12),Q(1,4),Q(2,3))
    X=(Q(1),Q(0)); P=(Q(1),Q(1))
    scores=(cap,cap-Q(1,2),cap-10**10)
    D=tuple(cap-r for r in scores)
    signs=(-1,1,-1)
    rhs=tuple((r, signs[(i+phase)%3]*e*D[i]) for i,r in enumerate(scores))
    Y=blend(rhs,w)
    owners=(0,1,2,2,2)
    coeff=(Q(1),Q(-2),Q(1,3),Q(-4),Q(8))
    axes=[]
    for j,owner in enumerate(owners):
        correction=signs[(j+phase)%3]*cost*w[owner]*D[owner]
        axes.append((Q(0),correction/coeff[j]))
        require(abs(coeff[j]*dot(P,axes[-1]))<=cost*w[owner]*D[owner])
    projected=blend(axes,coeff)
    Qpoint=tuple(y-p for y,p in zip(Y,projected))
    deficit=cap-dot(X,Y)
    require(deficit==dot(w,D))
    require(abs(dot(P,Y)-dot(X,Y))<=e*deficit)
    require(abs(dot(P,Qpoint)-dot(X,Y))<=(e+len(owners)*cost)*deficit)
    local_cases+=1
# One owner appearing three times can spend the owner's budget three times.
require(3*Q(1,4) > Q(1,4))


def solve(A,b):
    a=[list(row)+[z] for row,z in zip(A,b)]
    for j in range(len(a)):
        k=next(k for k in range(j,len(a)) if a[k][j])
        a[j],a[k]=a[k],a[j]
        p=a[j][j]
        a[j]=[x/p for x in a[j]]
        for k in range(len(a)):
            if k!=j:
                p=a[k][j]
                a[k]=[x-p*y for x,y in zip(a[k],a[j])]
    return tuple(row[-1] for row in a)

frame_cases=0
for scale,wd,c,U,phase in product((2,17,10**6), (0,1,2), (Q(1),Q(3,2)),
                                   (Q(1),Q(7,3)), range(5)):
    M=(Q(1),Q(scale),Q(scale**2+1))
    w=tuple((Q(1,20),Q(1,5),Q(3,4))[(i+wd)%3] for i in range(3))
    s=Q(1,64)/(c*U*sum(z*z for z in M))
    own=(0,1,2,0)
    S=[s*w[i]*M[i]**2 for i in own]
    D=[]
    for r,i in enumerate(own):
        D.append([Q(0) if j==i else U*w[i]*M[i]**2/(2*w[j]) for j in range(3)])
        require(dot(w,D[-1])<=U*w[i]*M[i]**2)
    signed_rows=[[(-1)**(r+j+phase)*c*s*D[r][j] for j in range(3)] for r in range(len(own))]
    E=[[(-1)**(r+l+phase)*c*s*s*D[r][own[l]] for l in range(len(own))] for r in range(len(own))]
    N=[[E[r][l]*S[l]/S[r] for l in range(len(own))] for r in range(len(own))]
    rhs=[dot(w, signed_rows[r])/S[r] for r in range(len(own))]
    require(all(2*sum(abs(x) for x in row)<=1 for row in N))
    require(all(abs(x)<=c*U for x in rhs))
    v=solve([[N[i][j]+(i==j) for j in range(len(own))] for i in range(len(own))],rhs)
    u=[x*s_i for x,s_i in zip(v,S)]
    for i,norm in enumerate(S):
        require(u[i]+dot(E[i],u)==dot(w,signed_rows[i]))
        require(abs(u[i])<=2*c*U*norm)
    frame_cases+=1
require(solve([[Q(1,4)]],[Q(1)])==(Q(4),))  # row smallness omitted

projection_cases=0
pythagorean_checks=0
for r,phase in product((Q(1,64), Q(3,7), Q(1,2), Q(5,8)),range(5)):
    W=((Q(1),r,Q(0),r/2),(Q(0),Q(1),r,Q(0)),(r/8,Q(0),Q(1),r))
    X=tuple(Q((phase+2*i)%7-3,i+1) for i in range(4))
    for k in range(1,4):
        for owners in combinations(range(len(W)),k):
            A=[W[i] for i in owners]
            G=[[dot(x,y) for y in A] for x in A]
            rhs=[dot(x,X) for x in A]
            u=solve(G,rhs)
            Qres=tuple(x-y for x,y in zip(X,blend(A,u)))
            require(all(dot(Qres,w)==0 for w in A))
            require(all(dot(row,u)==v for row,v in zip(G,rhs)))
            projection_cases+=1
            for delta in (Q(-2,3),Q(0),Q(1,9)):
                alteration=tuple(u_j+delta*(j+1) for j,u_j in enumerate(u))
                shifted=tuple(x-y for x,y in zip(X,blend(A,alteration)))
                diff=blend(A,tuple(t-u_j for t,u_j in zip(alteration,u)))
                require(dot(shifted,shifted)==dot(Qres,Qres)+dot(diff,diff))
                pythagorean_checks+=1

print(json.dumps(dict(exact_signed_matrix_cases=signed_cases,
    relative_centroid_and_axis_cases=local_cases, normalized_system_cases=frame_cases,
    exact_local_projection_cases=projection_cases, pythagorean_checks=pythagorean_checks,
    negative_controls=["nonzero affine masses", "duplicate owner budget counted once",
                       "normalized row smallness omitted"],
    scope="synthetic rational finite configurations; no unit-sphere realizability or limiting statement"),
    sort_keys=True, indent=2))
