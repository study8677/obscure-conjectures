from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict

def model(a,b,c,k):
    # Ordered basis edges: the mark, then its adjacent highs.
    W=[(0,1)]+[(0,j) for j in range(2,a+1)]
    W+=[(1,j) for j in range(2,2+c)]
    W+=[(1,j) for j in range(a+1,a+b-c)]
    W=list(map(set,W))
    N=len(W);d=a+b-c
    assert N==a+b-1
    G=[[int(i!=j and bool(u&v))for j,v in enumerate(W)]for i,u in enumerate(W)]
    r=[sum(row)for row in G]
    common=[[sum(x*y for x,y in zip(G[i],G[j])) for j in range(N)]for i in range(N)]
    TH=sum(G[i][j]for i,j in combinations(range(1,N),2))
    assert 2*TH+13*k>=128
    # Integer-scaled deficit for adjacent P pairs at the mark.
    fixed=sum(max(0,27-3*k-3*common[0][i])for i in range(1,N))
    if fixed>48-6*k:return None
    masks={}
    opts=[(0,1)] if c==0 else [(0,1),(1,0),(F(1,2),F(1,2))]
    for x,y in opts:
      # At a coordinate shared by both ends both pairings must be binary.
      vals=[tuple(set(F(v)-x for v in (0,1)) & set(F(v)-y for v in (0,1)))]
      vals=[vals[0] if j<2+c else (F(0)-x,F(1)-x) if j<=a else (F(0)-y,F(1)-y)
            for j in range(2,d)]
      for V in product(*vals):
        Z=(F(x),F(y),*V)
        q=sum(v*v for v in Z)
        if c==0:q-=(Z[0]-Z[1]-sum(Z[2:a+1])+sum(Z[a+1:]))**2/d
        if q>3:continue
        m=tuple(int(sum(Z[i]for i in e))for e in W)
        n=sum(m)
        if any(sum(x*y for x,y in zip(m,row))>(6 if s else 4)for s,row in zip(m,G)):continue
        masks[m]=min(q,masks.get(m,F(3)))
    M=sorted(masks)
    if not M:
        return ([[0]],[ -1 if k else 0],0,1)
    A=[[1]*len(M),[-sum(m[1:])for m in M]]
    B=[k,-(128-7*k-2*TH)]
    for j in range(1,N):
        A.append([m[j]for m in M]);B.append(9-common[0][j])
    for i,m in enumerate(M):
        eta=masks[m]
        cap=min(1 if sum(m)>4 else 168,int(F(2)/(eta-1))if eta>1 else 168)
        if cap<168:
            A.append([int(i==j)for j in range(len(M))]);B.append(cap)
    return A,B,1,len(M)
