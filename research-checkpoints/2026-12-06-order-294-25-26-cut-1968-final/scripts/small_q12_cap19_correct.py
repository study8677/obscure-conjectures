from itertools import combinations,product
from fractions import Fraction as F
from collections import defaultdict
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def colors(A):
    c=[sum(r)for r in A]
    while True:
        z=[(c[i],tuple(sorted(c[j]for j,v in enumerate(A[i])if v)))for i in range(len(A))]
        Mp={v:i for i,v in enumerate(sorted(set(z)))}
        d=[Mp[x]for x in z]
        if len(set(c))==len(Mp):
            return d,tuple(sorted(z))
        c=d
def iso(A,B,c,d):
    n=len(A);M={};U=set(range(n))
    V=[{j for j in range(n)if d[j]==c[i]}for i in range(n)]
    def S(i):
        return [j for j in sorted(V[i]&U)if all(A[i][k]==B[j][l]for k,l in M.items())]
    def go():
        if not U:return [M[i]for i in range(n)]
        i,Q=min(((i,S(i))for i in range(n)if i not in M),key=lambda x:len(x[1]))
        for j in Q:
            M[i]=j;U.remove(j);m=go()
            if m is not None:return m
            U.add(j);del M[i]
    return go()
def input():
 H=defaultdict(list)
 for fn in ('even_q12_cpp.raw','odd_q14_shapes.raw'):
  for l in open(fn):
   if not l.startswith('['):continue
   d=json.loads(l)
   n,m,e=d[:3]
   inside,st=d[-2:]
   N=n+m
   G=[[0]*N for _ in range(N)]
   for i,j in inside:G[i][j]=G[j][i]=1
   for j,s in enumerate(st,n):
    for i in range(n):
     if s>>i&1:G[i][j]=G[j][i]=1
   T={0:0}; todo=[0]; bip=True
   for i in todo:
    for j,b in enumerate(G[i]):
     if not b:continue
     if j not in T:T[j]=1-T[i];todo.append(j)
     elif T[j]==T[i]:bip=False
   assert len(T)==N
   P=sorted(range(N),key=T.get) if bip else list(range(N))
   p=sum(x==0 for x in T.values()) if bip else 0
   if bip:assert 8<=N<=12
   deg=[sum(r)for r in G]
   mix=[28-deg[i]-deg[j]for i,j in combinations(range(N),2)if G[i][j]]
   if mix.count(20)>12 or mix.count(18)>21 or mix.count(14)>33:continue
   c,k=colors(G)
   if any(iso(G,Q,c,f) is not None for Q,f in H[k]):continue
   H[k].append((G,c))
   R=[]
   for i,j in combinations(range(N),2):
    if G[i][j]:
     x=[0]*N;x[P.index(i)]=x[P.index(j)]=1;R.append(x)
   yield d,R,p
def system(R):
 n=len(R);d=len(R[0]);A=[[int(dot(x,y)==1)for y in R]for x in R]
 K=[26-sum(r)for r in A]
 H=[[(dot(a,b)==1) for b in R]for a in R]
 hist=[(h,8 if h==15 else 5 if h==17 else 1 if h==19 else 172)for h in range(1,20,2)]
 def choices():
  for u in product((-1,1),repeat=d):yield u
  for k in range(1,4):
   for ix in combinations(range(d),k):
    for c in product((-2,2),repeat=k):
     z=[0]*d
     for i,v in zip(ix,c):z[i]=v
     yield tuple(z)
 U=[]
 for z in choices():
  m=tuple(dot(x,z)for x in R)
  if not any(m)or any(x not in (0,2)for x in m):continue
  m=tuple(x//2 for x in m);r=sum(m);eta=F(dot(z,z),4)
  if any(dot(m,row)>(16 if m[i]else 14)for i,row in enumerate(A)):continue
  for h,_ in hist:
   if h<r:continue
   ext=h-r
   if eta+F(ext,ext+1)>3:continue
   U.append((m,z,h))
 rows=[[m[i]for m,z,h in U]for i in range(n)];b=K[:]
 for j in range(d):
  rows.append([z[j]for m,z,h in U]);b.append(2*(14-sum(x[j]for x in R)))
 E=len(b)
 for h,num in hist:
  rows.append([int(v==h)for m,z,v in U]);b.append(num)
 for i,r in enumerate(A):
  T=sum(r[j]*r[k]*A[j][k]for j,k in combinations(range(n),2))
  rows.append([-m[i]*(dot(m,r)+min(12,dot(m,r)+min(K[i]-1,25-h)-4))for m,z,h in U])
  b.append(-(14*K[i]-42+19*sum(r)-2*T))
 for i,j in combinations(range(n),2):
  rows.append([m[i]*m[j]for m,z,h in U]);b.append((19 if A[i][j]else 16)-dot(A[i],A[j]))
 by=defaultdict(list)
 for i,(m,z,h)in enumerate(U):
  by[z].append(i)
 for z,I in sorted(by.items()):
  m,_,h=U[I[0]];eta=F(dot(z,z),4)
  cap=min(1 if sum(m)>14 else 172,int(F(2)/(eta-1))if eta>1 else 172)
  if cap<172:rows.append([int(i in I)for i in range(len(U))]);b.append(cap)
 for f in [[(i,1)]for i in range(d)]+[[(i,1),(j,c)]for i,j in combinations(range(d),2)for c in (-1,1)]:
  w=sum(v for i,v in f)
  h=sum(sum(v*x[i]for i,v in f)**2 for x in R)
  row=[7*sum(v*z[i]for i,v in f)**2 for m,z,h in U]
  rows.extend([row,[-v for v in row]])
  b.extend([700*len(f)+2*w*w-28*h,28*h-196*len(f)-14*w*w])
 return rows,b,E,len(U),n
from bipart_small_h19_more import system as bip_system
def exact_system(R,p):
 return bip_system(R,p,19,14) if p else system(R)

if __name__=='__main__':
 from scipy.optimize import linprog
 import numpy as np
 for k,(desc,R,p) in enumerate(input()):
  A,b,E,M,n=exact_system(R,p);C=np.asarray(A,dtype=np.int64);w=C[:n].sum(axis=0)
  f=linprog(b,A_ub=-C.T,b_ub=[0]*M,bounds=[(-1,1)]*E+[(0,1)]*(len(b)-E))
  print(k,desc,M,f.success,f.fun,flush=True)
  if f.success and f.fun<-1.e-6:
   for rate in (100,1000,10000,100000,1000000):
    y=np.rint(f.x*rate).astype(np.int64);y[E:]=np.maximum(0,y[E:])
    y[:n]+=int(max(0,np.max((-y@C+w-1)//w,initial=0)))
    if np.min(y@C,initial=0)>=0 and y@b<0:
     print(json.dumps([k,[[j,int(v)]for j,v in enumerate(y)if v]],separators=(',',':')),flush=True)
     break
   else:raise ValueError(k)
