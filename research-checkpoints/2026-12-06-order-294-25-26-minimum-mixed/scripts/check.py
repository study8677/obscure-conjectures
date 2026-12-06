from fractions import Fraction as F
from itertools import combinations,product
from math import comb
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def params(k):
    for A in range(1,19):
      B=28-k-A
      if not A<=B<=18:continue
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
  key,sparse=json.loads(line); key=tuple(key)
  assert key not in ledger and sparse
  ledger[key]=sparse
 counts={}
 residual=[]
 for k in range(0,10,2):
  totals=[0,0,0,0] # arithmetic, no profiles, exact Farkas, attachment argument
  for A,B,p,q,t in params(k):
   key=(k,A,B,p,q,t)
   C,b,_,_=system(*key)
   if C is None:totals[0]+=1;continue
   if not C:totals[1]+=1;continue
   assert all(c[0]==1 for c in C) and b[0]==k
   if key not in ledger:totals[3]+=1;residual.append(key);continue
   y=[0]*len(b)
   for i,x in ledger.pop(key):
    assert type(i) is int and type(x) is int and 0<=i<len(y) and x and not y[i]
    y[i]=x
   assert all(x>=0 for x in y[1:])
   assert dot(y,b)<0 and min(dot(y,c) for c in C)>=0
   totals[2]+=1
  print('k',k,'arithmetic/no profiles/dual/attachment',*totals)
 assert not ledger and residual==[(8,2,18,0,7,1),(8,2,18,0,8,0),(8,2,18,0,8,1)]
 for _,A,B,p,q,t in residual:
  ports=B-2*q
  axes=1+q+ports
  extra=12-axes
  assert A==2 and B==18 and p==0 and extra==q-7
  assert 28-2*A>20
  if extra==0:
   assert ports>0
  else:
   assert extra==1 and ports==2
  print('attachment exclusion',q,t,'local axes',axes,'extra at most',extra)
 print('Every high has even mixed degree at least ten.')
if __name__=='__main__':
 import sys
 check(sys.argv[1])
