from fractions import Fraction as F
from math import ceil
from functools import lru_cache
@lru_cache(None)
def cap(a,b,p):
 U=0
 for h in range(1,min(b,35)+1):
    own=max(k*h+(a-k)*min(h,8 if k==p else 9)for k in range(min(a,p)+1))
    d=min(a,36-h,225//(h+1)-1)
    B=[a]*(b-h)+[d]*h
    other=max(sum(B[:k])+sum(min(z,8 if k==p else 9)for z in B[k:])for k in range(min(b,p)+1))
    U=max(U,min(own,other))
 return U

def rows(t):
 ans=[]
 for s in range(max(t,36-t),77-t):
  v=s+t;C=F(s*t,v);D=9-C
  if D<0:continue
  for p in range(1,8):
   U=min(273,cap(s,t,p),cap(t,s,p),(9*(v-1)+27*p)//2)
   if t>9:
      U=min(U,s*t-ceil(F((s-1)*(t-9)+(t-p)*(s-9),2)))
   for N in range(v-1,U+1):
    j=273-N
    if max(F(j,9 if p==7 else 36),F(1,2) if j else 0)<=D:
      ans.append((s,t,p,N,D))
 return ans
from math import comb
import sys
t=int(sys.argv[1])

def options():
 U=9-F(t*(36-t),36)
 def put(ty,r,m,p,c):
  if c>U or m<r:return
  for n in ([m] if p else range(1,m+1)):
   q=max(c,F(n,9)) if p==0 else c
   if q<=U:print(ty,0,0,r,n,p,int(1000000*q))
 for p in range(8):
  for r in range(6,9):put('E',r,r*(r+1)//2,p,[F(4,3),F(3,2),F(2)][r-6])
  for r in range(3,min(36,int(4*U))+1):
    h=max(0,r-11)
    miss=max(ceil(F(max(0,r-p)*h,2)),ceil(F(r*max(0,r-p-1)*h,2*(r-2))))
    m=min(comb(r,2)-miss,(9*r+27*p)//2,9*r)
    if p==1:m=min(m,max(5*(r-1),(9*r+min(11,r))//2))
    put('O',r,m,p,F(r,4))
  for r in range(2,25):
   for k in range(1,r):
    for a in range(1,r-k+1):
     if a==1 and r>21:continue
     m=min(a*(r-k-a)+2*k,(9*r+27*p)//2,36 if a==1 else 273)
     put('P',r,m,p,F(a))
  for v in range(2,77):
   for a in range(1,v//2+1):
    if v>=36 and a>t:continue
    b=v-a
    if a==1 and b>34:continue
    put('B',v-1,min(cap(a,b,p),cap(b,a,p),(9*(v-1)+27*p)//2),p,F(a*b,v))
options()
print('END')
for s,t,p,n,D in rows(t):
 print(s,p,n, -int(-D*1000000))
