from fractions import Fraction as F
from math import comb,isqrt
import sys
n=int(sys.argv[1]);T=n;S=10**6;ql=0
def emit(r,p,m,c):
 if m>=1 and c<=12:
  for k in (range(1,m+1) if p==0 else [m]):
   cx=max(c,F(k,9))if not p else c
   if cx<=12:print(r,p,k,int(cx*S),ql)
def trace_cap(r,p):return 9*r//2 if p==0 else (9*r+14*p)*81//161
from functools import lru_cache
@lru_cache(None)
def principal_side(A,B,p,N,cap):
    if not p:
        return N<=8*A and N*N<=(9*A-N)*(9*B-N)
    for j in range(min(p,A)+1):
        if j and cap<10:continue
        if j<p:
            q=min(A-j,p-j+(N-B)//9)
            if N<=j*cap+9*q+8*(A-j-q):return True
            continue
        low=max(j*10,N-8*(A-j))
        high=min(j*cap,N-(A-j))
        for D in range(low,high+1):
            rem=N-D
            x=9*(A-j)-rem
            rest=D-10*j
            w=0
            for _ in range(j):
                d=10+min(cap-10,rest);rest-=d-10
                w+=(2520//(d-9))*d*d
            y=2520*(9*B-N)+w
            if x>=0 and y>=0 and 2520*rem*rem<=x*y:return True
    return False
for v in range(2,n+1):
 r=v-1
 for a in range(1,v//2+1):
  if a>T:continue
  ql=int(a>=3)
  b=v-a;c=F(a*b,v)
  DX=min(b,int(23*F(v-1,v)+F(b*b,3*v*v)));DY=min(a,int(23*F(v-1,v)+F(a*a,3*v*v)))
  for p in range(min(8,r)+1):
   if a<=8 and p>a:continue
   if v>=20 and a>=2:DX=min(DX,13 if v>=41 else 16);DY=min(DY,13 if v>=41 else 16)
   if a==1:
    m=min(b,17,8 if p==0 else 17)
   else:
    def side(x,d):
     d=min(26,d)
     return max(j*d+(x-j)*min(d,8 if j==p else 9)for j in range(min(x,p)+1))
    m=min(a*b,isqrt(145*a*b),side(a,DX),side(b,DY))
   m=min(m,trace_cap(r,p),int(F(1863)*c/(81-c)))
   if a==2:
    if p>2:continue
    if v>=20:m=min(m,34)
   if 2<=a:
    if not p and a<=8:m=min(m,7*a)
    while m>=r and (not principal_side(a,b,p,m,DX) or not principal_side(b,a,p,m,DY)):m-=1
   if not p:m=min(m,int(9*c))
   if m>=r:emit(r,p,m,c)
ql=0
caps=(33,39,45,52,59,66,74,64)
def wedge(n,e):
 if n==0:return 0 if e==0 else 100000
 q,h=divmod(2*e,n)
 return (n-h)*q*(q-1)//2+h*q*(q+1)//2
for r in range(3,17):
 for p in range(9):
  m0=min(comb(r,2),trace_cap(r,p),caps[r-9]if r>=9 else 100,67 if r==15 and p==1 else 64 if r==14 and p==1 else 100)
  if not p:m0=min(m0,9*r//4)
  if r not in (14,15):
   if m0>=r:emit(r,p,m0,F(r,4))
   continue
  for j in range(r+1):
   c=F(r,4)
   delta=1-F(r-2*j,4)
   resid=4-c
   if r==14 and j==6:outside=1
   else:
     outside=0
     c+=delta*delta/resid
   E=[e for e in range(min(23,comb(r-j,2))+1)if wedge(r-j,e)<=43+e+outside]
   m=min(m0,j*(r-j)+max(E,default=-1000),62 if r==14 else 72 if r==15 else 100)
   if m>=r:emit(r,p,m,c)
for r,c,m in ((6,F(4,3),21),(7,F(3,2),27),(7,F(2),28),(8,F(2),36)):
 for p in range(9):emit(r,p,min(m,trace_cap(r,p)),c)
for r in range(2,17):
 for j in range(1,r):
  v=r-j
  for a in range(1,v+1):
   for p in range(9):
    m=min(a*(v-a)+2*j,trace_cap(r,p),13*a,9*a+4*p)
    if not p:m=min(m,9*a)
    if m>=r:emit(r,p,m,F(a))
