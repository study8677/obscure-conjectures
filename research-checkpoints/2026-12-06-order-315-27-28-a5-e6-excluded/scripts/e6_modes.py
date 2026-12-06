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
u=(0,0,0,0,0,0,2,2);v=(0,0,0,0,0,2,-2,0);o=(6,6,0,0,0,0,0,0)
E=[tuple(3*t for t in r) for r in R if dot(r,u)==dot(r,v)==0]
N=[r for r in E if dot(r,o)==36]
W=set()
for r in R:
 if not(dot(r,u) or dot(r,v)):continue
 g,h=dot(r,u),dot(r,v)
 assert g%4==h%4==0
 x=tuple(3*t-(2*g+h)//4*z-(g+2*h)//4*w for t,z,w in zip(r,u,v))
 W.add(x)
assert len(E)==72 and len(N)==20 and len(W-{(0,)*8})==54
V=sorted({r for r in E if dot(r,o)==36}|{r for r in W if dot(r,o)==36})
@lru_cache(None)
def model(k,C):
 H=[o]+[u for i,u in enumerate(N) if C>>i&1];n=len(H)
 M=[[dot(x,y)==36 for y in H]for x in H]
 assert all(M[0][i] for i in range(1,n))
 co=[sum(a and b for a,b in zip(M[0],row))for row in M]
 th=sum(M[i][j]for i,j in combinations(range(1,n),2))
 V0=[];masks=[];caps=[]
 for w in V:
  z=[dot(w,x)for x in H]
  if any(v not in (0,36) for v in z):continue
  z=tuple(v//36 for v in z)
  if any(sum(x*y for x,y in zip(z,row))>(15 if v else 11) for row,v in zip(M,z)):continue
  V0.append(w);masks.append(z)
  caps.append(min(1 if sum(z)>12 else 93,int(F(2)/(F(dot(w,w),36)-1))))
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
