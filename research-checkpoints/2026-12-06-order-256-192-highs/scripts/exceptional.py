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
def gen(n):
    g=[(0,0,0,0,0,0,2,-2)]
    for z in product((-1,1),repeat=5):
        if z.count(-1)%2:g.append((1,*z,1,-1))
    pairs=([(j,-1 if j==1 else 1) for j in range(1,6)] if n==22 else [(j,s) for j in range(1,4 if n==23 else 6) for s in (-1,1)])
    for j,s in pairs:
        v=[0]*8;v[0]=2;v[j]=2*s;g.append(tuple(v))
    assert len(g)==n
    return g
def system(n):
    g=gen(n); Q=[[dot(x,y) for y in g] for x in g]; ix=[]
    for j in range(n):
        cand=ix+[j]; I=inv([[Q[t][s] for s in cand] for t in cand])
        if I is not None:ix=cand
    I=inv([[Q[t][s] for s in ix] for t in ix]); assert len(ix)==7
    proj=[[sum(Q[t][ix[j]]*I[j][k] for j in range(7)) for k in range(7)] for t in range(n)]
    masks=[]
    for bits in product((0,1),repeat=7):
        w=[dot(z,bits) for z in I]
        if 4*dot(bits,w)>3:continue
        y=[dot(r,bits) for r in proj]
        if all(x in (0,1) for x in y) and any(y):masks.append(tuple(map(int,y)))
    adj=[[int(x==4) for x in row] for row in Q]
    deg=[sum(row) for row in adj]; k=[22-d for d in deg]
    assert all(x in (6,8,10) for x in k)
    T=[sum(adj[i][j]*adj[i][l]*adj[j][l] for j,l in combinations(range(n),2)) for i in range(n)]
    a=[];b=[]
    for i in range(n):
        r=[y[i]*dot(adj[i],y) for y in masks]
        a.append([-x for x in r]);b.append(-(2*(137-k[i]//2-T[i])-10*k[i]))
        for j,y in enumerate(masks):
            if r[j]>10:
                a.append([int(j==l) for l in range(len(masks))]);b.append(0)
    for i,j in combinations(range(n),2):
        a.append([y[i]*y[j] for y in masks]);b.append((14 if adj[i][j] else 10)-dot(adj[i],adj[j]))
    A=[list(masks[j])+[row[j] for row in a] for j in range(len(masks))]
    return A,k+b,len(masks)
rows=[json.loads(s) for s in open(sys.argv[1])]
assert [r[0] for r in rows]==[22,23,27]
for n,y in rows:
    A,b,count=system(n)
    assert len(y)==len(b) and all(type(x) is int for x in y)
    assert all(x>=0 for x in y[n:]) # columns for inequality slacks
    assert all(dot(y,c)>=0 for c in A) and dot(y,b)<0
    print(n,'nonempty masks',count,'strict separator',dot(y,b))
