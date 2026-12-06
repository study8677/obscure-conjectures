from fractions import Fraction as F
from itertools import product,combinations
import json,sys
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def root_shapes(p):
 r=10-2*p;n=11
 roots=[]
 def root(i,j,s=1):
  x=[0]*n;x[i]=1;x[j]=s
  roots.append(x)
 for i in range(r):
  root(0,2+i);root(1,2+i)
 for i in range(p):
  root(0,2+r+i);root(0,2+r+i,-1)
 for i in range(p-1):
  root(1,2+r+p+i);root(1,2+r+p+i,-1)
 return roots
def enhanced(R):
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
  rows.append([z[j]for m,q,z in U]);b.append(2*(28*int(j<2)-sum(x[j]for x in R)))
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
  w=sum(v for i,v in f if i<2)
  h=sum(sum(v*x[i]for i,v in f)**2 for x in R)
  row=[7*sum(v*z[i]for i,v in f)**2 for m,q,z in U]
  rows.extend([row,[-x for x in row]])
  b.extend([700*len(f)+8*w*w-28*h,28*h-196*len(f)-56*w*w])
 return rows,b,E,len(U),n
certs={}
for line in open(sys.argv[1]):
 p,y=json.loads(line)
 assert p not in certs
 certs[p]=y
for p in range(1,5):
 K,b,E,M,n=enhanced(root_shapes(p))
 terms=certs.pop(p)
 assert len({i for i,v in terms})==len(terms) and len(K)==len(b)
 assert all(type(i) is int and type(v) is int and 0<=i<len(K) and (i<E or v>=0) for i,v in terms)
 RHS=sum(b[i]*v for i,v in terms)
 assert all(sum(K[i][j]*v for i,v in terms)>=0 for j in range(M)) and RHS<0
 print(f'attachment shape {p}: {n} highs, {M} low profiles, exact separating RHS {RHS}')
assert not certs
