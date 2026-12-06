from itertools import combinations,product
from fractions import Fraction as F
from functools import lru_cache
def dot(x,y):return sum(a*b for a,b in zip(x,y))
R=[]
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  x=[0]*8;x[i]=a;x[j]=b;R.append(tuple(x))
for s in range(256):
 if s.bit_count()%2==0:R.append(tuple(1 if s>>i&1 else -1 for i in range(8)))
u=(0,0,0,0,0,0,2,2);o=(0,0,0,0,0,0,2,-2)
E=[r for r in R if not dot(r,u)]
N=[r for r in E if dot(r,o)==4]
W={tuple(t-dot(r,u)*z//8 for t,z in zip(r,u)) for r in R if abs(dot(r,u))==4}
assert len(E)==126 and len(N)==32 and len(W)==56
V=sorted({r for r in E if dot(r,o)==4}|{r for r in W if dot(r,o)==4})
@lru_cache(None)
def model(k,C):
 H=[o]+[u for i,u in enumerate(N) if C>>i&1];n=len(H)
 M=[[dot(x,y)==4 for y in H]for x in H]
 assert all(M[0][i] for i in range(1,n))
 co=[sum(a and b for a,b in zip(M[0],row))for row in M]
 th=sum(M[i][j]for i,j in combinations(range(1,n),2))
 V0=[];masks=[];caps=[]
 for w in V:
  z=[dot(w,x)for x in H]
  if any(v not in (0,4) for v in z):continue
  z=tuple(v//4 for v in z)
  if any(sum(x*y for x,y in zip(z,row))>(15 if v else 11) for row,v in zip(M,z)):continue
  V0.append(w);masks.append(z)
  caps.append(min(1 if sum(z)>12 else 93,int(F(2)/(F(dot(w,w),4)-1))))
 need=max(472-16*k-2*th,(472-k)//2-th-k*(k-1)//2)
 A=[[1]*len(V0),[-(sum(z)-1) for z in masks]]
 B=[k,-need]
 for j in range(1,n):
  A.append([z[j] for z in masks]);B.append(19-co[j])
 for i,c in enumerate(caps):
  A.append([int(i==j)for j in range(len(caps))]);B.append(c)
 for z0 in sorted({z for z in masks if sum(z)>12}):
  A.append([int(z==z0) for z in masks]);B.append(1)
 return A,B,V0,masks
