from fractions import Fraction as F
from math import comb
from itertools import combinations
from collections import Counter

def model(A0,B0,p,q,c,k):
    # Each incident high is (endpoint center index, external label index, sign).
    q0=q
    sides=[[],[]]; j=2
    for u,n in ((0,p),(1,q)):
      for _ in range(n):
        sides[u].extend(((u,j,1),(u,j,-1)));j+=1
    for _ in range(c):
      sides[0].append((0,j,1));sides[1].append((1,j,1));j+=1
    for u,N in ((0,A0),(1,B0)):
      for _ in range(N-1-len(sides[u])):
        sides[u].append((u,j,1));j+=1
    W=[(0,1,1)]+sides[0]+sides[1];N=len(W)
    D=[]
    for u,v,s in W:
      row=[0]*j;row[u]=1;row[v]=s;D.append(row)
    G=[[int(sum(a*b for a,b in zip(x,y))==1)for y in D]for x in D]
    co=[sum(x*y for x,y in zip(G[0],r))for r in G]
    TH=sum(G[i][l]for i,l in combinations(range(1,N),2))
    C=[[]for _ in range(j)]
    for u,v,s in W[1:]:C[v].append((u,s))
    tree=not(p or q or c)
    gauge=[1,-1]+[-1 if C[u][0][0]==0 else 1 for u in range(2,j)]
    M={}
    assert j>=6 and (not tree or j>=12)
    centers=[(0,1),(1,0)]
    if not tree and j<=12:centers.append((F(1,2),F(1,2)))
    for a,b in centers:
      z=[a,b];opts=[]
      for L in C[2:]:
        S={L[0][1]*(v-z[L[0][0]])for v in (0,1)}
        for u,s in L[1:]:S&={s*(v-z[u])for v in (0,1)}
        opts.append(sorted(S))
      def go(i,n):
        if n>((6 if j==12 else 4 if j<=16 else 3) if tree else 3):return
        if i==j:
          q=F(n)
          if tree and 2*n>j:return
          if tree:q-=F(sum(a*b for a,b in zip(z,gauge))**2,j)
          if q>3:return
          if z[0]==F(1,2) and q==3:
            if c:uc=[F(1,2)]*j
            else:
              assert p or q0
              uc=[int(bool(p)),int(bool(q0))]+[int(not (p if L[0][0]==0 else q0)) for L in C[2:]]
            if sum(x*y for x,y in zip(z,uc))!=1:return
          v=tuple(sum(a*b for a,b in zip(z,d))for d in D)
          assert v[0]==1 and all(t in (0,1)for t in v)
          if any(sum(a*b for a,b in zip(v,r))>(15 if x else 11)for x,r in zip(v,G)):return
          M[v]=min(q,M.get(v,F(3)));return
        for a in opts[i-2]:
          z.append(a);go(i+1,n+a*a);z.pop()
      go(2,a*a+b*b)
    U=sorted(M)
    A=[[1]*len(U),[-sum(u[1:])for u in U]]
    B=[k,-max(472-16*k-2*TH,(472-k)//2-TH-comb(k,2))]
    for i in range(1,N):
      A.append([u[i]for u in U]);B.append(19-co[i])
    for i,u in enumerate(U):
      norm=M[u]
      cap=min(1 if sum(u)>12 else 93,int(F(2)/(norm-1))if norm>1 else 93)
      if cap<93:A.append([int(i==j)for j in range(len(U))]);B.append(cap)
    return A,B,1,len(U)
