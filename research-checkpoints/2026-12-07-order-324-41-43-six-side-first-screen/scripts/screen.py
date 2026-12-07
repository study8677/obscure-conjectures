from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from collections import Counter
from math import ceil,floor
@lru_cache(None)
def cap(a,b,p,K,f,c):
    U=a*(f-1)
    for q in range(1,a+1):
     for h in range(f,min(b,36,K)+1):
        if q>=7 and 2*(K-9)-c>0 and (q-6)*(2*(K-9)-c)**2>q*(q-1)*c*c:continue
        for j in range(min(q,p)+1):
         if j and h<10:continue
         if not j and h>9:continue
         U=max(U,j*h+(q-j)*min(8 if j==p else 9,h)+(a-q)*(f-1))
    return U
@lru_cache(None)
def model(s):
 t=6;v=s+t;D=F(36,5)-F(t*s,v)
 X=[];badx=set();bady=set()
 for a,b,c,d in product(range(5),repeat=4):
    m=a+b+c+d
    if m>4:continue
    A=a-b;B=c-d
    E=m-F((A-B)**2,v);x=1-F(t*A+s*B,v)
    if x*x<=D*(4-E):
     X.append((A,B,m,E,x*x))
     if b:badx.add(c)
     if d:bady.add(a)
 f=max(badx,default=0)+1;g=max(bady,default=0)+1
 def comark(z):
    h=F(2*z,v);norm=2-F(4,v);P2=F(36,5);L=2-F(8,v)
    r=1/P2+(L-h/P2)**2/(norm-h*h/P2)
    return min(5,int(3/(r-1))) if r>1 else 5
 return X,D,max(1,f),max(1,g),comark(t),comark(s)
def solve():
 stats=Counter();candidates=[]
 for s,p,N in (map(int,x.split())for x in open('profiles.txt')):
  t=6;v=s+t;X,D,f,g,cx,cy=model(s)
  if p==0 and N>9*F(t*s,v):continue
  stats['p cap']+=1
  U=187-2*N+9*v-5*D
  V=41*D+F(5,9)*D*D-(172-N)
  ks=max(ceil(F(N+152*min(x[0]for x in X),s)),45-floor(F(N+152*max(x[1]for x in X),t)))
  ke=min(floor(F(N+152*max(x[0]for x in X),s)),45-ceil(F(N+152*min(x[1]for x in X),t)))
  if N>(f-1)*s:ks=max(ks,f)
  if N>(f-1)*(s-1)+t:ks=max(ks,9)
  if N>(g-1)*t:ke=min(ke,45-g)
  if N>(g-1)*(t-1)+s:ke=min(ke,36)
  for k in range(ks,ke+1):
    if N>cap(s,t,p,k,f,cx) or N>cap(t,s,p,45-k,g,cy):continue
    stats['cap']+=1
    if U<(1-F(4,v))*((s-t)*k+45*t-2*N) or V<0:continue
    stats['trace']+=1
    candidates.append((s,p,N,k,f,g))
 print(stats,flush=True)
 for k in sorted(set(z[3]for z in candidates)):
    z=[r for r in candidates if r[3]==k]
    print(k,len(z),min(r[0]for r in z),max(r[0]for r in z),min(r[2]for r in z),max(r[2]for r in z),sorted({r[4:]for r in z}),flush=True)
 return candidates
if __name__=='__main__':
 z=solve()
 with open('survivors.txt','w')as f:
    for r in z:print(*r,file=f)
