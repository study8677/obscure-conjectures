from fractions import Fraction as F
from itertools import combinations,product
from math import comb
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def params(k):
    for A in range(1,16):
      B=28-k-A
      if not A<=B<=15:continue
      for p in range(0,((A-1)//2 if A in range(8,19,2) else 0)+1):
       for q in range(0,((B-1)//2 if B in range(8,19,2) else 0)+1):
        for t in range(1+min(A-1-2*p,B-1-2*q)):
         yield A,B,p,q,t
def build(A,B,p,q,t):
    C=A-1-2*p-t;D=B-1-2*q-t
    cls=[(0,)]*C+[(1,)]*D+[(0,1)]*t+[(0,0)]*p+[(1,1)]*q
    n=2+len(cls)
    H=[]
    a=[0]*n;a[0]=a[1]=1;H.append(a)
    for j,E in enumerate(cls,2):
     for l,i in enumerate(E):
      v=[0]*n;v[i]=1;v[j]=-1 if l and i==E[0] else 1;H.append(v)
    E=[[int(dot(x,y)==1)for y in H]for x in H]
    Th=sum(E[i][j]for i,j in combinations(range(1,len(H)),2))
    return H,E,Th,cls
def profiles(H,E,cls,full):
    n=len(H[0]);D={}
    def put(Z,n0):
        V=tuple(int(dot(r,Z))for r in H)
        if any(dot(V,row)>(16 if t else 14)for row,t in zip(E,V)):return
        D[V]=n0
    if not full:
        for k in range(1,n):
            n0=k-F(k*k,n)
            if n0>3:continue
            for L in combinations(range(n-2),k-1):
                V=[0]*n;V[1]=1
                for j in L:V[2+j]=1 if cls[j]==(0,)else -1
                put(V,n0)
        return D
    for a in (0,1,F(1,2)):
        P=[]
        for I in cls:
            V=[]
            for b in (F(0),F(1)):
                x=b-(a if I[0]==0 else 1-a)
                if len(I)>1:
                    sig=1 if I[1]!=I[0] else -1
                    f=(a if I[1]==0 else 1-a)+sig*x
                    if f not in (0,1):continue
                V.append(x)
            P.append(V)
        val=[F(0)]*(len(P)+1)
        for j in range(len(P)-1,-1,-1):
            val[j]=val[j+1]+min((x*x for x in P[j]),default=4)
        c=[a,1-a]
        def R(i,q):
            if q+val[i]>3:return
            if i==len(P):put(c,q);return
            for x in P[i]:c.append(x);R(i+1,q+x*x);c.pop()
        R(0,dot(c,c))
    return D
def system(k,A,B,p,q,t):
 H,E,T,cls=build(A,B,p,q,t)
 if T+16*k<226-k//2:return None,None,0,0
 if sum(max(0,19-k-dot(row,E[0]))for row in E[1:])+2*k>42:return None,None,0,0
 D=profiles(H,E,cls,bool(p or q or t))
 if not D:return [],[],T,0
 data=sorted(D)
 cols=[[1,-sum(V[1:])]for V in data]
 rhs=[k,-(452-17*k-2*T)]
 for j,row in enumerate(E[1:],1):
    rhs.append(19-dot(row,E[0]))
    for col,V in zip(cols,data):col.append(V[j])
 for j,V0 in enumerate(data):
    eta=D[V0]
    cap=min(k,1 if sum(V0)>14 else k,int(F(2)/(eta-1))if eta>1 else k)
    if cap==k:continue
    rhs.append(cap)
    for i,col in enumerate(cols):col.append(int(i==j))
 return cols,rhs,T,len(D)
def check(file):
 ledger={}
 for line in open(file):
  key,sparse=json.loads(line);key=tuple(key)
  assert key not in ledger and sparse
  ledger[key]=sparse
 counts=[0,0,0]
 residual=[]
 for A,B,p,q,t in params(14):
  key=(14,A,B,p,q,t)
  C,b,_,_=system(*key)
  if C is None:counts[0]+=1;continue
  if not C:counts[1]+=1;continue
  if key not in ledger:residual.append(key);continue
  assert all(c[0]==1 for c in C) and b[0]==14
  y=[0]*len(b)
  for i,x in ledger.pop(key):
   assert type(i) is int and type(x) is int and 0<=i<len(y) and x and not y[i]
   y[i]=x
  assert all(x>=0 for x in y[1:])
  assert dot(y,b)<0 and min(dot(y,c) for c in C)>=0
  counts[2]+=1
 assert not ledger and len(residual)==20
 residual=[key for key in residual if not (key[2]==12 and (key[4] or key[5]))]
 assert all(key[3]==key[4]==0 for key in residual)
 residual=[key for key in residual if key[5]<2]
 assert residual==[(14,1,13,0,0,0),(14,2,12,0,0,0),(14,3,11,0,0,0)]
 print('mixed degree fourteen: arithmetic/no profile/dual',*counts)
 print('three ordinary residual modes',residual)
if __name__=='__main__':
 import sys
 check(sys.argv[1])
