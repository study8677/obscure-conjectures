from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from itertools import product
import sys

W=1000000
@lru_cache(None)
def edge_cap(a,b,e,p):
    # a-side parity e, b-side parity 1-e
    ans=0
    rnd=lambda z,o:z-((z-o)%2)
    limA=35 if a+b<35 else (26 if a<=5 else 27)
    limB=35 if a+b<35 else (26 if b<=5 else 27)
    for h in range(1 if e else 2,min(b,limA)+1,2):
        own=max(k*h+(a-k)*min(h,rnd(8 if k==p else 9,e)) for k in range(min(a,p)+1))
        d=rnd(min(a,limB,36-h,(859//(2*h+1)-1)//2),1-e)
        if d < (1 if not e else 2):continue
        hi=rnd(min(a,limB),1-e)
        B=[hi]*(b-h)+[d]*h
        other=max(sum(B[:k])+sum(min(z,rnd(8 if k==p else 9,1-e)) for z in B[k:]) for k in range(min(b,p)+1))
        ans=max(ans,min(own,other))
    return ans

@lru_cache(None)
def cap(s,t,p):
    ans=0
    for e in (0,1):
        a,b=(s,t) if e else (t,s)
        if a%2 or b<1 or a<2:continue
        # a odd-degree, b even-degree
        N=min(edge_cap(a,b,1,p),edge_cap(b,a,0,p),
              (9*(s+t-1)+27*p)//2)
        if a>=10 and b>=10 and min(a,b)>p:
            u,v=sorted((a,b))
            N=min(N,u*v-ceil(F((v-1)*(u-9)+(u-p)*(v-9),2)))
        ans=max(ans,N-N%2)
    return ans

def choices(H,R,P,cutoff,large_t,U):
 def emit(r,m,p,c):
    if m<r or c>U:return
    m=min(m,H);m-=m%2
    for n in ([m] if p else range(2,m+1,2)):
        if n<r:continue
        z=max(c,F(n,9)) if p==0 else c
        if z<=U:print('X',0,0,r,n,p,int(z*W))
 for p in range(P+1):
    for r in range(6,9):emit(r,min(r*(r+1)//2,(9*r+27*p)//2),p,[F(4,3),F(3,2),F(2)][r-6])
    # Petal owner side must be even, has at least two sites.
    for r in range(4,21):
      for k in range(1,r-2):
        v=r-k
        for a in range(2,v,2):
          emit(r,min(a*(v-a)+2*k,(9*r+27*p)//2),p,F(a))
    for v in range(2,R+2):
      for a in range(1,v//2+1):
        if v>cutoff and a>large_t:continue
        b=v-a
        if F(a*b,v)>U:continue
        if a==1 and b>34:continue
        emit(v-1,cap(a,b,p),p,F(a*b,v))

def coarse(H,R,P,cutoff,t):
 for s in range(max(t,cutoff+1-t),R+2-t):
  v=s+t
  C=F(s*t,v);D=9-C
  if D<0:continue
  for p in range(P+1):
    for n in range(v-1+(v-1)%2,min(H,cap(s,t,p))+1,2):
      j=H-n
      if p==0 and n>9*C:continue
      if max(F(j,9 if p==P else 36),F(1,2) if j else 0)>D:continue
      yield s,p,n,D

if __name__=='__main__':
 H,R,P,cutoff,large_t=map(int,sys.argv[1:6])
 U=F(9) if large_t==0 else 9-F(large_t*(cutoff+1-large_t),cutoff+1)
 choices(H,R,P,cutoff,large_t,U)
 print('END')
 if large_t==0: print(R,P,H,9*W)
 else:
    for s,p,n,D in coarse(H,R,P,cutoff,large_t):
      print(R-s-large_t+1,P-p,H-n,ceil(D*W),s,p,n)
