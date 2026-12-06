from itertools import product,combinations
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
import sys

def host_graphs(D,t):
 P=list(combinations(range(t),2))
 if t==2:yield [(0,1,D)];return
 assert t==4
 for a in range(D+1):
  for b in range(a,D+1):
   c=D-a-b
   if b<=0 or c<b:continue
   yield [(0,1,a),(0,2,b),(0,3,c),(1,2,c),(1,3,b),(2,3,a)]

def one_base(D,t,edges):
 N=t+D*t//2
 cap={}
 for a in product(range(t),repeat=t):
  if min(a) or any(m and abs(a[u]-a[v])>1 for u,v,m in edges):continue
  S0=-sum(a);Q0=sum(x*x for x in a);r0=0; free=[]
  for i,j,m in edges:
   if not m:continue
   b=-min(a[i],a[j])
   if a[i]!=a[j]:
    S0+=m*b;Q0+=m*b*b;r0+=m
   else:
    S0+=m*b;Q0+=m*b*b
    free.append((m,2*b+1))
  for cs in product(*(range(m+1)for m,w in free)):
   s=S0+sum(cs);r=r0+2*sum(cs)
   Q=Q0+sum(c*w for c,(m,w) in zip(cs,free))
   e=N*Q-s*s
   if 0<=e<=3*N:cap[r]=min(cap.get(r,3*N),e)
 return {r:F(e,N)for r,e in cap.items()}

def group_cap(D,t):
 cap={}
 for E in host_graphs(D,t):
  for r,e in one_base(D,t,E).items():
   cap[r]=min(cap.get(r,F(3)),e)
 return sorted(cap.items())

def aggregate(m,vals):
 caps={(0,0):F(0)}
 for k in range(m):
  tmp={}
  for (r,h),y in caps.items():
   for z,e in vals:
    if y+e>3:continue
    key=(r+z,0)
    tmp[key]=min(tmp.get(key,F(3)),y+e)
  caps=tmp
 return [(r,v)for (r,_),v in sorted(caps.items())]

def model(a,b):
 T=[
   (2,[(r,F(r*(12-r),12)) for r in range(12)],22*16),
   (2,[(0,F(0)),(5,F(3,2)),(10,F(1))],20*18),
   (len(a),group_cap(12,a[0]),48*14),
   (len(b),group_cap(8,b[0]),32*18),
 ]
 rows=[aggregate(m,vals)for m,vals,target in T]
 P=[]
 for U in product(*rows):
  h=sum(r for r,e in U);nu=sum(e for r,e in U)
  if h%2 and h<=23 and nu<=3:
   P.append((h,*(r for r,e in U)))
 return sorted(set(P)),[v for m,c,v in T]
if __name__=='__main__':
 for D in (8,12):
  for t in (2,4):print('tables',D,t,group_cap(D,t),flush=True)
 for A,B in product(((2,2),(4,)),repeat=2):
  P,V=model(A,B);print('model',A,B,len(P),V,flush=True)
