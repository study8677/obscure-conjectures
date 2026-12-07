from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
def tuples(choices,L):
 if len(choices)==0:yield ();return
 for choice in choices[0]:
  p,n=choice
  if p+n<=L:
   for tail in tuples(choices[1:],L-p-n):yield (choice,)+tail



def shapes(b,N,p,k):
 c=N-b;v=b+2
 if not 1<=c<=b:return []
 L=4 if v>=26 else 5
 out=[]
 for d0 in range(c,min(16,b)+1):
  d1=N-d0
  if not c<=d1<=d0:continue
  d=(d0,d1)
  if any(z>=L and z>k or z>=L+10 and z!=k for z in d):continue
  A=d0-9+F(d0-c,8)+F(c,7);B=d1-9+F(d1-c,8)+F(c,7);D=A*B-F(c*c,49)
  mode=1 if D<0 else (1+(D>0)if A+B>0 else 0)
  if mode!=p:continue
  if d0!=16:
   out.append(tuple((m,n,-1)for m,n in ((1,d0-c),(2,d1-c),(3,c))if n))
   continue
  for t in ([7,8,16] if L==5 else [7,8]):
   for s in range(max(0,t-d0+c),min(c,t)+1):
    if (s and t<8)or(c-s and d0-t<8):continue
    if d1==16 and ((s and t-s)or(c-s and (d0-t)-(c-s))):continue
    if t==8 and s>c-s:continue
    out.append(tuple((m,n,j)for m,n,j in ((1,t-s,0),(1,d0-c-t+s,1),(2,d1-c,-1),(3,s,0),(3,c-s,1))if n))
 return sorted(set(out))

def desc(G):
 H=[tuple(i for i in range(2)if m>>i&1)for m,n,j in G]
 n=[n for m,n,j in G];z=[j for m,n,j in G];b=sum(n);v=b+2
 d=tuple(sum(n[j]for j,h in enumerate(H)if i in h)for i in range(2))
 return H,n,z,b,v,d,sum(d)

def eqn(G):return 1+2+len(G)+5
@lru_cache(None)
def cols(G):
 H,n,z,b,v,d,N=desc(G);D=12-F(2*b,v);L=4 if v>=26 else 5
 occ=[(m,i)for m,h in enumerate(H)for i in h]
 allowed=[(p,w)for p in range(L+1)for w in range(L+1-p)]
 rect=[tuple(next((i for i,(m,n,j0)in enumerate(G)if m==m0 and j0==j),None)for m0 in (1,3))for j in (0,1)]
 out=[]
 marks=[(0,)if h>=L+10 else (0,1)if h>=L else (-1,0,1) for h in d]
 for x in product(*marks):
  s0=sum(map(abs,x))
  pos=[]
  for j,h in enumerate(H):
   q=[]
   for p,w in allowed:
    if p+w>n[j]:continue
    V=([]if not p else [1])+([]if not w else[-1])+([]if p+w==n[j]else [0])
    if all(y+x[i]in(0,1)for y in V for i in h):q.append((p,w))
   pos.append(q)
  for c in tuples(pos,L-s0):
   s=s0+sum(a+w for a,w in c)
   B=[p-w for p,w in c];A=sum(x);C=sum(B);S=A-C
   if s==5 and abs(S)!=5:continue
   e=s-F(S*S,v);y=1-F(b*A+2*C,v)
   if e>4 or y*y>D*(4-e):continue
   h0=sum(d[i]*x[i]for i in range(2))+sum(len(g)*t for g,t in zip(H,B))
   if not 0<=h0<=23:continue
   atoms=[[(1,p),(0,n[j]-p-w),(-1,w)]for j,(p,w)in enumerate(c)]
   yl=[sum(cnt for m,h in enumerate(H)if i in h for zz,cnt in atoms[m]if x[i]+zz==1)for i in range(2)]
   if max(yl)>10:continue
   w=sum(comb(s,2)for s in yl)+sum(cnt*comb(sum(x[i]+zz==1 for i in h),2)for m,h in enumerate(H)for zz,cnt in atoms[m])
   if w>43+min(23,h0+int(27*(4-e))):continue
   tri=[sum(cnt*(yl[i]-1+sum(x[j]+zz==1 for j in H[m])-1)for zz,cnt in atoms[m]if x[i]+zz==1)for m,i in occ]
   ex=[p+w-(F(t*t,u)if u else 0)for (p,w),t,u in zip(c,B,n)]
   pc=[sum(c[j][0] for j,zz in enumerate(z) if zz==g)for g in (0,1)]
   er=[(x[1]*(B[u]*n[w]-B[w]*n[u])if u is not None and w is not None else 0)for u,w in rect]
   out.append((1,*x,*B,comb(pc[0],2),comb(pc[1],2),pc[0]*pc[1],*er,-e,-y*y,y*y,*ex,(x[0]-x[1])**2,*tri,*[-t for t in tri]))
 return sorted(set(out))

def rhs(G,k):
 H,n,z,b,v,d,N=desc(G);D=12-F(2*b,v)
 U=107-2*N+9*v-F(3,2)*D
 V=23*D+D*D/3-(221-N)
 L=9*D+F(3,2)*D*D-(221-N)
 ex=[(9-len(h))*max(0,u-1)for u,h in zip(n,H)]
 lo=[];hi=[]
 for m,h in enumerate(H):
  for i in h:
   hx=d[i]+len(h)-2
   if hx>25:return None
   g=156+hx-comb(d[i]-1,2)-comb(len(h)-1,2)
   lo.append(n[m]*(g-comb(25-hx,2)))
   hi.append(-n[m]*g)
 P=[sum(v for m,v,z in G if z==t)for t in (0,1)]
 R=[sum(n for m,n,z in G if z==t and m==1)*sum(n for m,n,z in G if z==t and m==3)for t in (0,1)]
 return (103,*[k-e for e in d],*[u*(27-k-len(h))for u,h in zip(n,H)],2*comb(P[0],2),2*comb(P[1],2),P[0]*P[1],*R,
         -U,-V,L,*ex,18-N,*lo,*hi)
