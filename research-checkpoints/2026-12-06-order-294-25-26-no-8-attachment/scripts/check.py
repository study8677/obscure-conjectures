from fractions import Fraction as F
from itertools import product,combinations
import json,sys
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def enhanced(R,hub_side):
 n=len(R);d=len(R[0]);A=[[int(dot(x,y)==1)for y in R]for x in R]
 def masks():
  for s in product((-1,1),repeat=d):yield s
  for k in range(1,4):
   for ix in combinations(range(d),k):
    for c in product((-2,2),repeat=k):
     z=[0]*d
     for i,v in zip(ix,c):z[i]=v
     yield tuple(z)
 U=[]
 for z in masks():
  m=tuple(dot(x,z) for x in R)
  if not any(m) or any(x not in (0,2)for x in m):continue
  m=tuple(x//2 for x in m)
  if any(dot(m,row)>(16 if m[i]else 14)for i,row in enumerate(A)):continue
  U.append((m,F(dot(z,z),4),z))
 K=[26-sum(r)for r in A]
 rows=[[m[i]for m,q,z in U]for i in range(n)]
 b=K[:]
 for j in range(d):
  rows.append([z[j]for m,q,z in U]);b.append(2*(28*int(j in hub_side)-sum(x[j]for x in R)))
 E=len(b)
 for i,r in enumerate(A):
  T=sum(r[j]*r[k]*A[j][k]for j,k in combinations(range(n),2))
  rows.append([-m[i]*dot(m,r)for m,q,z in U]);b.append(-(452-17*K[i]-2*T))
 for i,j in combinations(range(n),2):
  rows.append([m[i]*m[j]for m,q,z in U]);b.append((19 if A[i][j]else 16)-dot(A[i],A[j]))
 for i,(m,q,z) in enumerate(U):
  cap=min(1 if sum(m)>14 else 172,int(F(2)/(q-1))if q>1 else 172)
  if cap<172:rows.append([int(i==j)for j in range(len(U))]);b.append(cap)
 vecs=[[(i,1)]for i in range(d)]+[[(i,1),(j,c)]for i,j in combinations(range(d),2)for c in (-1,1)]
 for f in vecs:
  w=sum(v for i,v in f if i in hub_side)
  h=sum(sum(v*x[i]for i,v in f)**2 for x in R)
  row=[7*sum(v*z[i]for i,v in f)**2 for m,q,z in U]
  rows.extend([row,[-x for x in row]])
  b.extend([700*len(f)+8*w*w-28*h,28*h-196*len(f)-56*w*w])
 return rows,b,E,len(U),n
def read_shapes(file):
 for ix,line in enumerate(open(file)):
  p,axes,V,*data=map(int,line.split())
  P=data[:V]; adj=data[V:]
  assert len(adj)==V and sum(P)+V==axes
  color={0:0};todo=[0]
  for i in todo:
   for j in range(V):
    if adj[i]>>j&1:
     c=1-color[i]
     if j not in color: color[j]=c;todo.append(j)
     else: assert color[j]==c
  assert len(todo)==V and all(not P[i] or color[i]==0 for i in range(V))
  R=[]
  def root(i,j,s=1):
   x=[0]*axes;x[i]=1;x[j]=s;R.append(x)
  for i in range(V):
   for j in range(i+1,V):
    if adj[i]>>j&1:root(i,j)
  k=V
  for i,z in enumerate(P):
   for _ in range(z):
    root(i,k);root(i,k,-1);k+=1
  yield ix,R,{i for i in range(V)if color[i]==0}
ledger={}
for line in open(sys.argv[2]):
 i,y=json.loads(line)
 assert i not in ledger
 ledger[i]=y
count=0
for i,X,hub in read_shapes(sys.argv[1]):
 A,b,E,M,n=enhanced(X,hub)
 y=ledger.pop(i)
 assert len({j for j,v in y})==len(y) and len(A)==len(b)
 assert all(type(j) is int and type(v) is int and 0<=j<len(b) and (j<E or v>=0) for j,v in y)
 rhs=sum(b[j]*v for j,v in y)
 assert rhs<0 and all(sum(A[j][k]*v for j,v in y)>=0 for k in range(M))
 print(f'shape {i}: {n} highs, {M} columns, exact dual RHS {rhs}')
 count+=1
assert not ledger and count==24
