from itertools import combinations,product
from fractions import Fraction as F
from collections import defaultdict
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def system(R,p,hcap=15,o=2):
 n=len(R);d=len(R[0]);q=d-p;A=[[int(dot(x,y)==1)for y in R]for x in R];K=[26-sum(r)for r in A]
 def choices():
  for sz in range(1,(6 if d<=12 else 4)+1):
   for ix in combinations(range(d),sz):
    for v in product((-1,1),repeat=sz):
     y=[0]*d
     for i,x in zip(ix,v):y[i]=x
     s=sum(y)
     z=tuple((d*y[i]-s)*(1 if i<p else -1)for i in range(d))
     eta=F(dot(z,z),d*d)
     if eta<=3:yield z,eta
 U=[];seen=set()
 for z,eta in choices():
  if z in seen:continue
  seen.add(z)
  x=tuple(dot(a,z)for a in R)
  if not any(x)or any(v not in (0,d)for v in x):continue
  x=tuple(v//d for v in x);r=sum(x)
  if any(dot(x,row)>(16 if x[i]else 14)for i,row in enumerate(A)):continue
  for h in range(1,hcap+1,2):
   if h>=r and eta+F(h-r,h-r+1)<=3:U.append((x,z,h,eta))
 rows=[[m[i]for m,z,h,eta in U]for i in range(n)];b=K[:]
 for j in range(d):
  rows.append([z[j]for m,z,h,eta in U]);b.append(28*(q if j<p else p)-d*sum(x[j]for x in R))
 E=len(b)
 rows.append([int(h>=15)for m,z,h,eta in U]);b.append(o)
 for i,r in enumerate(A):
  T=sum(r[j]*r[k]*A[j][k]for j,k in combinations(range(n),2))
  rows.append([-m[i]*(dot(m,r)+min(12,dot(m,r)+min(K[i]-1,25-h)-4))for m,z,h,eta in U])
  b.append(-(14*K[i]-42+19*sum(r)-2*T))
 for i,j in combinations(range(n),2):
  rows.append([m[i]*m[j]for m,z,h,eta in U]);b.append((19 if A[i][j]else 16)-dot(A[i],A[j]))
 groups=defaultdict(list)
 for i,(m,z,h,eta) in enumerate(U):groups[z].append(i)
 for z,I in sorted(groups.items()):
  m,_,h,eta=U[I[0]]
  cap=min(1 if sum(m)>14 else 172,int(F(2)/(eta-1))if eta>1 else 172)
  if cap<172:rows.append([int(i in I)for i in range(len(U))]);b.append(cap)
 for f in [[(i,1)]for i in range(d)]+[[(i,1),(j,c)]for i,j in combinations(range(d),2)for c in (-1,1)]:
  w=sum(v*(q if i<p else p)for i,v in f)
  df=sum(v*(1 if i<p else -1)for i,v in f)
  base=21*(d*d*len(f)-d*df*df)
  h=21*d*d*sum(sum(v*x[i]for i,v in f)**2 for x in R)
  row=[21*sum(v*z[i]for i,v in f)**2 for m,z,h,eta in U]
  rows.extend([row,[-v for v in row]])
  b.extend([25*base+6*w*w-h,h-7*base-42*w*w])
 return rows,b,E,len(U),n
def shapes():
 # one degree-seven hub neighbourhood, plus one leaf
 p=10; q=4; edges=[]
 missing=[0,0,0,1,1,2,2,3,3]
 for i,s in enumerate(missing):
  edges.extend((i,p+j)for j in range(q)if j!=s)
 edges.append((9,10))
 L=[]
 for i,j in edges:
  r=[0]*(p+q);r[i]=r[j]=1;L.append(r)
 yield '7hub-1leaf',L,p
 p=9;R=[]
 for i in range(7):
  for j in range(9,12):
   z=[0]*12;z[i]=z[j]=1;R.append(z)
 for i in (7,8):
  z=[0]*12;z[i]=z[9]=1;R.append(z)
 yield '3-9-small',R,p

import sys
D={}
for line in open(sys.argv[1]):
 k,y=json.loads(line)
 assert k not in D
 D[k]=y
for key,R,p in shapes():
 A,b,E,M,n=system(R,p,15,12);y=D.pop(key)
 assert len({j for j,v in y})==len(y)
 assert all(type(j) is int and type(v) is int and 0<=j<len(b) and (j<E or v>=0)for j,v in y)
 value=sum(b[j]*v for j,v in y)
 assert value<0 and all(sum(A[j][c]*v for j,v in y)>=0 for c in range(M))
 print(f'{key}: {M} low profiles; exact RHS {value}')
assert not D and 89+F(5,2)*12<122
assert 112+12<132 and all((109-2*g)%11 for g in (0,13,24,26))
