#!/usr/bin/env python3
"""Exact finite support-separation and zero-sum coefficient-pivot checks."""
from fractions import Fraction as F
from itertools import product
import json


def check(ok):
    if not ok:
        raise ValueError("finite exact identity failed")


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def mv(m,v):
    return tuple(dot(a,v) for a in m)


def mix(vectors, scalars):
    return tuple(dot(c,scalars) for c in zip(*vectors))


def solve(cols,b):
    a=[list(row)+[c] for row,c in zip(zip(*cols),b)]
    for k in range(len(a)):
        i=next(i for i in range(k,len(a)) if a[i][k])
        a[k],a[i]=a[i],a[k]
        p=a[k][k]
        a[k]=[x/p for x in a[k]]
        for i in range(len(a)):
            if i!=k:
                p=a[i][k]
                a[i]=[x-p*y for x,y in zip(a[i],a[k])]
    return tuple(row[-1] for row in a)


support=0
# Enumerate small nonacute SPD block Gram matrices and all nonnegative
# coefficient vectors in a finite alphabet. Strict diagonal dominance
# gives definiteness; the tests evaluate the exact Gram products.
for a,b,c in product((F(0),F(-1,4),F(-1,2)),repeat=3):
    G=((F(2),a,b),(a,F(2),c),(b,c,F(2)))
    for x,y in product(product(range(3),repeat=3),repeat=2):
        if not any(x) or not any(y):
            continue
        rx,ry=mv(G,x),mv(G,y)
        if min(rx)<0 or min(ry)<0:
            continue
        z=tuple(s+t for s,t in zip(x,y))
        selected=tuple(i for i in range(3) if z[i]>0)
        omitted=tuple(i for i in range(3) if not z[i])
        check(all(G[i][j]==0 for i,j in product(selected,omitted)))
        check(all(not x[i] and not y[i] for i in omitted))
        support+=1

pivots=0
for t,h,style in product((5,8,13,21,34),(2,3),(0,1,2)):
    # h children have sign-opposed internal coordinates, plus a
    # shared cross-child positive simplex of rank h-1.
    dims=2*h-1
    unit=tuple(tuple(F(i==j) for i in range(dims)) for j in range(dims))
    q=unit[h:]+(mix(unit[h:],(-1,)*(h-1)),)
    ell=(F(1,h),)*h
    L=tuple(F(t**(1+(i+style)%3)) for i in range(h))
    masses=tuple(x/l for x,l in zip(ell,L))
    J=1/sum(masses)
    lam=tuple(J*m for m in masses)
    scales=tuple(L[i]*t**2 for i in range(h))
    sites=[]
    old=[]
    for i in range(h):
        drift=mix((q[i],unit[(i+1)%h]),(L[i],L[i]/t))
        sites.extend((mix((drift,unit[i]),(1,scales[i])),
                      mix((drift,unit[i]),(1,-scales[i]))))
        old.extend((lam[i]/2,lam[i]/2))
    before=mix(sites,old)
    bs=[]
    H=[]
    for i in range(h):
        bs.append(tuple(lam[i]/2 if j==2*i else -lam[i]/2 if j==2*i+1 else F(0) for j in range(2*h)))
        H.append(lam[i]*scales[i])
    for i in range(h-1):
        bs.append(tuple(lam[i]*(old[j]/lam[i] if j//2==i else 0)-lam[i]*old[j] for j in range(2*h)))
        H.append(J)
    check(all(sum(b)==0 and all(abs(x)<=y for x,y in zip(b,old)) for b in bs))
    columns=tuple(tuple(x/H_i for x in mix(sites,b)) for b,H_i in zip(bs,H))
    eta=solve(columns,tuple(-x/J for x in before))
    moved=tuple(w+sum(J*e*v[i]/hier for e,v,hier in zip(eta,bs,H)) for i,w in enumerate(old))
    check(min(moved)>0 and sum(moved)==1 and mix(sites,moved)==(0,)*dims)
    pivots+=1
print(json.dumps({"guard_support_block_separations":support,
                  "joint_positive_convex_pivot_merges":pivots,
                  "scope":"Finite rational support, pivot, and exact affine identities only; not a proof of asymptotic convergence."},
                 sort_keys=True,indent=2))
