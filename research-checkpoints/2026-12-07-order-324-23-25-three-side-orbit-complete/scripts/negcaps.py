from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

H=tuple(tuple(i for i in range(3) if m>>i&1)for m in range(1,8))
def desc(n):
 b=sum(n);v=b+3
 d=tuple(sum(n[j]for j,m in enumerate(H)if i in m)for i in range(3))
 return b,v,d,sum(d)
def orbits(n):
 return [(j,i)for j,m in enumerate(H)if n[j] for i in m]
def tuples(choices,L):
 if len(choices)==0:yield ();return
 for choice in choices[0]:
  p,n=choice
  if p+n<=L:
   for tail in tuples(choices[1:],L-p-n):yield (choice,)+tail

@lru_cache(maxsize=1200)
def cols(n):
 b,v,d,N=desc(n);D=12-F(3*b,v)
 L=4 if v>=26 else 5
 allowed=[(a,b)for a in range(L+1)for b in range(L+1-a)]
 out=[];idx=orbits(n)
 marks=[(0,)if e>=L+10 else (0,1)if e>=L else (-1,0,1)for e in d]
 for x in product(*marks):
  sx=sum(map(abs,x))
  if sx>L:continue
  pos=[]
  for j,h in enumerate(H):
   q=[]
   for a,b0 in allowed:
    if a+b0>n[j]:continue
    G=([]if not a else [1])+([]if not b0 else[-1])+([]if a+b0==n[j] else[0])
    if all(z+x[i]in(0,1)for z in G for i in h):q.append((a,b0))
   pos.append(q)
  for c in tuples(pos,L-sx):
   m0=sx+sum(p+w for p,w in c)
   C=[p-w for p,w in c];A=sum(x);B0=sum(C);S=A-B0
   if m0==5 and abs(S)!=5:continue
   e=m0-F(S*S,v);y=1-F(b*A+3*B0,v)
   if e>4 or y*y>D*(4-e):continue
   hlow=sum(d[i]*x[i]for i in range(3))+sum(len(s)*t for s,t in zip(H,C))
   if not 0<=hlow<=23:continue
   atom=[[(1,p),(0,n[j]-p-w),(-1,w)]for j,(p,w)in enumerate(c)]
   yl=[sum(ct for m,h in enumerate(H)if i in h for z,ct in atom[m]if x[i]+z==1)for i in range(3)]
   if max(yl)>10:continue
   w=sum(comb(z,2)for z in yl)+sum(ct*comb(sum(x[i]+z==1 for i in h),2)for m,h in enumerate(H)for z,ct in atom[m])
   if w>43+min(23,hlow+int(27*(4-e))):continue
   tri=[sum(ct*(yl[i]-1+(sum(x[j]+z==1 for j in H[m])-1))
          for z,ct in atom[m]if x[i]+z==1)for m,i in idx]
   ex=[p+n0-(F(A0*A0,u)if u else 0)for (p,n0),A0,u in zip(c,C,n)]
   # In addition to same-mask contrasts, use all three small-side pair contrasts.
   cx=[(x[i]-x[j])**2 for i,j in [(0,1),(0,2),(1,2)]]
   ff=[]
   for positive in ((0,1),(0,2),(1,2),(0,1,2)):
    j=len(positive); neg=L-j
    enabled=(L==4 and (j==3 or (j==2 and v>=33))) or (L==5 and (j==3 or (j==2 and v==25)))
    exact=tuple(i for i,h in enumerate(x)if h==1)==positive and sum(w for p,w in c)==neg
    ff.append(-int(enabled and exact))
   out.append((1,*x,*C,-e,-y*y,y*y,*ex,*cx,*tri,*[-t for t in tri],*[-w for p,w in c],*ff))
 return sorted(set(out))

def rhs(n,k):
 b,v,d,N=desc(n);D=12-F(3*b,v)
 U=107-2*N+9*v-F(3,2)*D
 V=23*D+D*D/3-(221-N)
 L=9*D+F(3,2)*D*D-(221-N)
 ex=[(9-len(s))*max(0,n[j]-1)for j,s in enumerate(H)]
 cx=[18-d[i]-d[j] for i,j in [(0,1),(0,2),(1,2)]]
 lo=[];hi=[]
 for m,i in orbits(n):
    hx=d[i]+len(H[m])-2
    if hx>25:return None
    g=156+hx-comb(d[i]-1,2)-comb(len(H[m])-1,2)
    lo.append(n[m]*(g-comb(25-hx,2)))
    hi.append(-n[m]*g)
 L0=4 if v>=26 else 5
 h=b-3;Q=12*v*(2*v-4)-h*h;Z=12*(2*v-2*L0)-h
 leaf=103 if Z*Z<=11*Q else min(103,36*Q//(Z*Z-11*Q))
 negcap=[u*(leaf if len(s)==1 else 1 if len(s)>=L0-2 else 103)for u,s in zip(n,H)]
 return (103,*[k-x for x in d],*[u*(27-k-len(s)) for u,s in zip(n,H)],-U,-V,L,*ex,*cx,*lo,*hi,*[-x for x in negcap],-1,-1,-1,-1)
