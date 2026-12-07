from fractions import Fraction as F
from itertools import product
from functools import lru_cache
import sys

@lru_cache(None)
def cap(a,b,p,K,qmin,c):
    U=a*(qmin-1)
    for q in range(1,a+1):
     for h in range(qmin,min(b,36,K)+1):
      if q>=7 and 2*(K-9)-c>0 and (q-6)*(2*(K-9)-c)**2>q*(q-1)*c*c:continue
      for k in range(min(q,p)+1):
        if k and h<10:continue
        if not k and h>9:continue
        m=k*h+(q-k)*min(8 if k==p else 9,h)+(a-q)*(qmin-1)
        U=max(U,m)
    return U

@lru_cache(None)
def model(s):
 t=7;v=s+t;C=F(t*s,v);D=F(36,5)-C
 X=[]
 for A,B,m in product(range(-4,5),range(-4,5),range(5)):
    if abs(A)+abs(B)>m or (m-A-B)%2:continue
    E=m-F((A-B)**2,v);x=1-F(t*A+s*B,v)
    if x*x<=D*(4-E):X.append((A,B,m,E,x*x))
 safe=3 if (1-F(-7+3*s,v))**2>D*F(16,v) else 4
 def comark(z):
    h=F(2*z,v);norm=2-F(4,v)
    P2=F(36,5)
    const=2-F(8,v)
    rat=1/P2+(const-h/P2)**2/(norm-h*h/P2)
    return min(5,int(3/(rat-1)))
 cX,cY=comark(t),comark(s)
 return X,D,safe,cX,cY


dual = {
 (21,100):(-12,159,200,-182,-200),
 (21,101):(0,6,7,-7,-4),
 (21,102):(4,53,57,-63,-4),
 (21,103):(4,53,57,-63,-4),
 **{(22,n):(29,410,440,-484,-29) for n in range(104,108)}
}
pending=set(dual)
stats=[0,0,0]
for s,p,N in (map(int,line.split())for line in open(sys.argv[1])):
 t=7;v=s+t;X,D,safe,cX,cY=model(s)
 if p==0 and N>9*F(t*s,v):
    continue
 assert N>(safe-1)*s and N>7*3
 know_k=9 if N>(safe-1)*(s-1)+t else safe
 stats[0]+=1
 for k in range(know_k,42):
  Ky=45-k
  if N>cap(s,t,p,k,safe,cX) or N>cap(t,s,p,Ky,4,cY):continue
  stats[1]+=1
  U=187-2*N+9*v-5*D
  if k>=9 and (1-F(4,v))*((s-t)*k+45*t-2*N)>U:continue
  stats[2]+=1
  if k==9:
     assert N>(safe-1)*(s-1)+t
     continue
  assert k==10 and p==4 and (s,N) in pending
  pending.remove((s,N))
  a,b,c,d,e=dual[s,N]
  assert d<=0 and e<=0
  assert all(a+b*A+c*B+d*cost+e*x2<=0 for A,B,m,cost,x2 in X)
  V=41*D+F(5,9)*D*D-(172-N)
  assert a*152+b*(s*k-N)+c*(7*Ky-N)+d*U+e*V>0
assert not pending
assert stats==[7727,14576,2142]
print('Outside budget profiles:',stats[0])
print('After safe degree and side weight caps:',stats[1])
print('After trace:',stats[2])
print('Eight k=10 profiles fail exact linear certificates. Every remaining profile has k=9.')
