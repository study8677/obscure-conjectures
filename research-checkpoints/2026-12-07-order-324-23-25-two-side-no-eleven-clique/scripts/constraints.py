from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
H=((0,),(1,),(0,1))
def desc(n):
 b=sum(n);c=n[2];v=b+2
 d=(n[0]+c,n[1]+c);N=sum(d)
 return b,v,d,N
def orbits(n):
 return [(m,i)for m,s in enumerate(H)if n[m]for i in s]
@lru_cache(None)
def cols(n):
 Bv,v,d,N=desc(n);C=F(2*Bv,v);D=12-C
 L=4 if v>=26 else 5
 allowed=[(a,b)for a in range(L+1)for b in range(L+1-a)]
 B=[]
 for x in product((-1,0,1),repeat=2):
  pos=[]
  for m,h in enumerate(H):
   q=[]
   for a,b in allowed:
    if a+b>n[m]:continue
    G=([]if not a else [1])+([]if not b else[-1])+([]if a+b==n[m] else [0])
    if all(z+x[i]in(0,1)for z in G for i in h):q.append((a,b))
   pos.append(q)
  for c in product(*pos):
   m0=sum(abs(z)for z in x)+sum(a+b for a,b in c)
   if m0>L:continue
   C=[a-b for a,b in c];A=sum(x);B0=sum(C);S=A-B0
   if m0==5 and abs(S)!=5:continue
   e=m0-F(S*S,v);y=1-F(Bv*A+2*B0,v)
   if e>4 or y*y>D*(4-e):continue
   hlow=sum(d[i]*x[i]for i in range(2))+sum(len(s)*t for s,t in zip(H,C,strict=True))
   if not 0<=hlow<=23:continue
   atom=[[(1,a),(0,n[i]-a-b),(-1,b)]for i,(a,b)in enumerate(c)]
   yl=[sum(ct for m,h in enumerate(H)if i in h for z,ct in atom[m]if x[i]+z==1)for i in range(2)]
   if max(yl)>10:continue
   w=sum(comb(z,2)for z in yl)+sum(ct*comb(sum(x[i]+z==1 for i in h),2)
       for m,h in enumerate(H)for z,ct in atom[m])
   if w>43+min(23,hlow+int(27*(4-e))):continue
   tri=[sum(ct*(yl[i]-1+(sum(x[j]+z==1 for j in H[m])-1))
        for z,ct in atom[m]if x[i]+z==1)for m,i in orbits(n)]
   ex=[a+b-(F(A*A,u)if u else 0)for (a,b),A,u in zip(c,C,n,strict=True)]
   B.append((1,*x,*C,-e,-y*y,y*y,*ex,*tri,*[-t for t in tri]))
 return sorted(set(B))
def rhs(n,k):
 b,v,d,N=desc(n);D=12-F(2*b,v)
 U=107-2*N+9*v-F(3,2)*D
 V=23*D+D*D/3-(221-N)
 L=9*D+F(3,2)*D*D-(221-N)
 ex=[(9-len(s))*max(0,n[i]-1)for i,s in enumerate(H)]
 lo=[];hi=[]
 for m,i in orbits(n):
    hx=d[i]+len(H[m])-2
    if hx>25:return None
    g=156+hx-comb(d[i]-1,2)-comb(len(H[m])-1,2)
    lo.append(n[m]*(g-comb(25-hx,2)))
    hi.append(-n[m]*g)
 return (103,k-d[0],k-d[1],*[u*(27-k-len(s)) for u,s in zip(n,H,strict=True)],-U,-V,L,*ex,*lo,*hi)
def collect(data):
    D=defaultdict(set)
    for a,b,p,N,k in data:
        if a!=2:continue
        for n in possible(b,N,p):
            D[n].add(k)
    return D
