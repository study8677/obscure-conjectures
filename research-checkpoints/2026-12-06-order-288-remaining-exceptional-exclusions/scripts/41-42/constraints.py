from itertools import product,combinations
from fractions import Fraction as F
import json,sys
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def inv(A):
    n=len(A); B=[list(map(F,row))+[F(int(i==j)) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        p=next((i for i in range(j,n) if B[i][j]),None)
        if p is None:return None
        B[p],B[j]=B[j],B[p]; B[j]=[x/B[j][j] for x in B[j]]
        for i in range(n):
            if i!=j:
                scale=B[i][j]; B[i]=[u-scale*v for u,v in zip(B[i],B[j])]
    return [row[n:] for row in B]
def system(g):
    n=len(g); Q=[[dot(x,y) for y in g] for x in g]; ix=[]
    for j in range(n):
        cand=ix+[j]; I=inv([[Q[t][s] for s in cand] for t in cand])
        if I is not None:ix=cand
    I=inv([[Q[t][s] for s in ix] for t in ix]); assert 6<=len(ix)<=7
    proj=[[sum(Q[t][ix[j]]*I[j][k] for j in range(len(ix))) for k in range(len(ix))] for t in range(n)]
    masks=[]
    for bits in product((0,1),repeat=len(ix)):
        w=[dot(z,bits) for z in I]
        if 4*dot(bits,w)>3:continue
        y=[dot(r,bits) for r in proj]
        if all(x in (0,1) for x in y) and any(y):masks.append(tuple(map(int,y)))
    adj=[[int(x==4) for x in row] for row in Q]
    deg=[sum(row) for row in adj]; k=[42-d for d in deg]
    assert all(x in (26, 28, 30, 32) for x in k)
    T=[sum(adj[i][j]*adj[i][l]*adj[j][l] for j,l in combinations(range(n),2)) for i in range(n)]
    z0=F(36*44,288)
    dx=lambda z:z*z+(1-36-44)*z+36*44-z0
    lowhi=dx(41)*dx(42)
    maxne=max(x for x in range(41+1) if (x-z0)**2<=lowhi)
    masks=[y for y in masks if all(dot(adj[i],y)<= (30 if y[i] else maxne) for i in range(n))]
    a=[];b=[]
    for i in range(n):
        r=[y[i]*dot(adj[i],y) for y in masks]
        a.append([-x for x in r]);b.append(-(2*(665-k[i]//2-T[i])-30*k[i]))
        for j,y in enumerate(masks):
            if r[j]>30:
                a.append([int(j==l) for l in range(len(masks))]);b.append(0)
    for i,j in combinations(range(n),2):
        a.append([y[i]*y[j] for y in masks]);b.append((34 if adj[i][j] else 30)-dot(adj[i],adj[j]))
    for j,y in enumerate(masks):
        v=[y[i] for i in ix]
        eta=4*dot(v,[dot(w,v) for w in I])
        if eta>1:
            a.append([int(j==l) for l in range(len(masks))])
            b.append(int(F(2)/(eta-1)))
    A=[list(masks[j])+[row[j] for row in a] for j in range(len(masks))]
    return A,k+b,len(masks)
