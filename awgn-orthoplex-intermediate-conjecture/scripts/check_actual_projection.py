#!/usr/bin/env python3
"""Exact rational block-axis, owned Gram and nested residual fixtures."""
from fractions import Fraction as Q
import json


def require(ok, which):
    if not ok:
        raise ValueError(which)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def scale(a,x):
    return tuple(a*b for b in x)


def combo(a,vecs):
    return tuple(dot(a,q) for q in zip(*vecs))


def solve(M,b):
    n=len(b)
    a=[list(r)+[x] for r,x in zip(M,b)]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j])
        a[k],a[j]=a[j],a[k]
        p=a[j][j]
        a[j]=[x/p for x in a[j]]
        for i in range(n):
            if i!=j:
                a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return [r[-1] for r in a]


def projection(W,X):
    G=[[dot(u,v) for v in W] for u in W]
    rhs=[dot(u,X) for u in W]
    a=solve(G,rhs)
    return a,sub(X,combo(a,W))


blocks=owned=pair=full=0
for seed in range(29):
    for T in [17,31,67,137,257,521]:
        s=Q(1,T)
        d=6
        E=[tuple(Q(int(j==i)) for j in range(d)) for i in range(d)]
        W=[]
        Z=[]
        for i in range(4):
            r=s*s*Q(1+(seed+3*i)%6,7)
            W.append(add(scale((1-r*r)/(1+r*r),E[i]),scale(2*r/(1+r*r),E[(i+1)%4])))
            z=add(scale(Q((seed+2*i)%5-2,4),E[4]),scale(Q((seed+3*i)%7-3,5),E[5]))
            Z.append(add(z,scale(s*Q((i+seed)%3-1,4),E[(i+2)%4])))
        V=[[add(scale(s,z),scale(Q(sgn),w)) for sgn in [-1,1]] for z,w in zip(Z,W)]
        K=max([Q(0)]+[T*T*dot(x,y) for i in range(4) for j in range(i)
                          for x in V[i] for y in V[j]])
        D=[[Q(0) if i==j else K-dot(Z[i],Z[j]) for j in range(4)] for i in range(4)]
        for i in range(4):
            for j in range(4):
                if i!=j:
                    require(D[i][j]>=0 and abs(dot(W[i],Z[j]))<=s*D[i][j]
                            and abs(dot(W[i],W[j]))<=s*s*D[i][j],"actual signed axis bound")
                    blocks+=1
        weights=[Q(seed%7+1,seed%7+4),Q(3,seed%7+4)]
        b=[weights[0],weights[1],Q(1,3),Q(2,3)]
        M=[1+sum(abs(x) for x in z) for z in Z]
        groups=[[0,1],[2,3]]
        coarse=[]
        for group in groups:
            U=max(sum(b[j]*D[i][j] for j in group)/(b[i]*M[i]*M[i]) for i in group)
            x=combo([b[i] for i in group],[Z[i] for i in group])
            basis=[W[i] for i in group]
            coeff,p=projection(basis,x)
            scale_i=[s*b[i]*M[i]*M[i] for i in group]
            G=[[dot(W[i],W[j]) for j in group] for i in group]
            N=[[(G[ii][jj]-int(ii==jj))*scale_i[jj]/scale_i[ii]
                for jj in range(len(group))] for ii in range(len(group))]
            v=[a/q for a,q in zip(coeff,scale_i)]
            rhs=[dot(w,x)/q for w,q in zip(basis,scale_i)]
            require(all(v[ii]+dot(N[ii],v)==rhs[ii] for ii in range(len(group))),
                    "normalized Gram is exact")
            charge=sum(U*(s*M[i])**2 for i in group)
            require(2*charge<=1 and all(abs(a)<=2*U*q for a,q in zip(coeff,scale_i)),
                    "owned coefficient envelope")
            require(all(dot(w,p)==0 for w in basis),"local residual exact")
            coarse.append((x,p,U,coeff))
            _,Rf=projection(W,p)
            _,Rx=projection(W,x)
            require(Rf==Rx and all(dot(w,Rf)==0 for w in W),"nested local/full residual")
            full+=1
            owned+=1
        X,P,UA,_=coarse[0]
        Y,Qp,UB,_=coarse[1]
        ef=sum(2*UA*(s*M[i])**2 for i in groups[0])
        ds=K-dot(X,Y)
        for j in groups[1]:
            dj=K-dot(X,Z[j])
            require(abs(dot(X,Z[j])-dot(P,Z[j]))<=ef*dj
                    and abs(dot(P,W[j]))<=(1+ef)*s*dj,"physical exterior estimates")
        cost=max(2*UB*(1+ef)*(s*M[j])**2 for j in groups[1])
        require(abs(dot(P,Qp)-dot(X,Y))<=(ef+len(groups[1])*cost)*ds,
                "two-sided relative transfer")
        pair+=1
print(json.dumps({"block_axis_cross_checks":blocks,"owned_gram_systems":owned,
                  "nested_exact_residuals":full,"two_projection_scores":pair,
                  "range":"exact finite rational fixtures; no convergence or spherical induction checked"},
                 sort_keys=True,indent=2))
