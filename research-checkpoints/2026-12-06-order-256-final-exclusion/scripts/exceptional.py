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
    deg=[sum(row) for row in adj]; k=[30-d for d in deg]
    assert all(x in (14,16,18,20) for x in k)
    T=[sum(adj[i][j]*adj[i][l]*adj[j][l] for j,l in combinations(range(n),2)) for i in range(n)]
    a=[];b=[]
    for i in range(n):
        r=[y[i]*dot(adj[i],y) for y in masks]
        a.append([-x for x in r]);b.append(-(2*(300-k[i]//2-T[i])-18*k[i]))
        for j,y in enumerate(masks):
            if r[j]>18:
                a.append([int(j==l) for l in range(len(masks))]);b.append(0)
    for i,j in combinations(range(n),2):
        a.append([y[i]*y[j] for y in masks]);b.append((22 if adj[i][j] else 18)-dot(adj[i],adj[j]))
    A=[list(masks[j])+[row[j] for row in a] for j in range(len(masks))]
    return A,k+b,len(masks)
cases=[s.split()[1:] for s in open(sys.argv[1]) if s.startswith("COMP ")]
rows=[json.loads(s) for s in open(sys.argv[2])]
assert len(cases)==len(rows)==29
for i,(case,crt) in enumerate(zip(cases,rows)):
    q,n,*z=map(int,case)
    j,m,n0,y=crt;assert (i,q,n)==(j,m,n0) and len(z)==8*n
    g=[tuple(z[k:k+8]) for k in range(0,len(z),8)]
    A,b,nm=system(g)
    assert len(y)==len(b) and all(type(x) is int for x in y)
    assert all(x>=0 for x in y[n:])
    assert dot(y,b)<0 and all(dot(y,c)>=0 for c in A)
    print(i,q,n,nm,dot(y,b))
