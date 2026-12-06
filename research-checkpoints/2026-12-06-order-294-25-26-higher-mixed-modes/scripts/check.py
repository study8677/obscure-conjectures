from fractions import Fraction as F
from itertools import combinations,product
from math import comb
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def params(k):
    for A in range(1,16):
      B=28-k-A
      if not A<=B<=15:continue
      for p in (0,):
       for q in (0,):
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
def verify(file):
 with open(file)as f: ledger={tuple(k):v for k,v in map(json.loads,f)}
 bans={(16,3,9,1),(16,3,9,2),(16,2,10,1),(16,5,7,1),(16,5,7,4),(16,6,6,4),
       (18,2,8,1),(18,4,6,2),(18,5,5,2),(18,5,5,4)}
 for k in (16,18,20):
  residual=[]
  count=0
  for A,B,p,q,t in params(k):
   key=(k,A,B,p,q,t)
   C,b,*_=system(*key)
   if not C:continue
   if key not in ledger:
    residual.append((k,A,B,t))
    continue
   sparse=ledger.pop(key)
   assert len({j for j,v in sparse})==len(sparse)
   assert all(type(j) is int and type(v) is int and 0<=j<len(b) and (j==0 or v>=0)for j,v in sparse)
   assert sum(b[j]*v for j,v in sparse)<0
   assert all(sum(c[j]*v for j,v in sparse)>=0 for c in C)
   count+=1
  assert {r for r in bans if r[0]==k}<=set(residual)
  rem=[r[1:] for r in residual if r not in bans]
  print(f'k={k}: {count} integer duals; remaining (A,B,triangles): {rem}')
 assert not ledger
 for M in range(17):
  b=2*M-8
  d={0:0} if b>=0 else {}
  for w in [2]+[1]*8+[0]:
   e={}
   for x,v in d.items():
    for n in range(M+1):
     if x+w*n<=b:
      key=x+w*n
      e[key]=max(e.get(key,0),v+n*(M-n))
   d=e
  assert max(d.values(),default=-1)<4*comb(M,2)
 assert 2*(8+6)==28 and all(4*M-28>4*M-34 for M in range(17))
 assert 2*M-8>2*M-10
 assert 8+2*2==12 and 18-12>2
 assert [M for M in range(19) if 4*M-42>=2*max(0,M-4)]==[17,18]
 print('pure ordinary marks only; these necessary lists are not constructions')
if __name__=='__main__':
 import sys
 verify(sys.argv[1])
