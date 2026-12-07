from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement,product
S=(7,9,11,13);C=F(25,3)
B=[(i,j)for i in range(2,10)for j in range(i,10,2)if i+j>=8]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def stars(n,i=0):
 if i==len(S):
  if n==0:yield ()
  return
 for h in range(n//S[i]+1):
  for rest in stars(n-h*S[i],i+1):yield h,*rest
def startr(s):
 c=F(s,s+1)
 return (2*s+39*c-s+8*(s-1)*c-9*s-30*c/C)/25
profiles=[]
def blocks(bound,cost,start=0,taken=()):
 if len(taken)>=3:
  for ns in stars(bound):
   if sum(u*F(x,x+1)for u,x in zip(ns,S))<=cost and sum(u*startr(x)for u,x in zip(ns,S))<=6:
    profiles.append((*[v for pair in taken for v in pair],*ns))
 for k in range(start,len(B)):
  a,b=B[k];w=F(a*b,a+b)
  if a*b<=bound and w<=cost:
   blocks(bound-a*b,cost-w,k,(*taken,(a,b)))
blocks(84,C)
def model(p,ext=()):
 ns=p[-4:]
 shapes=[(a,b,1)for a,b in zip(p[:-4:2],p[1:-4:2],strict=True)]+[(1,s,n)for s,n in zip(S,ns)if n]
 N=len(shapes);G=[i for i,(a,b,n) in enumerate(shapes)for _ in range(n)]
 W=[n*F(a*b,a+b)for a,b,n in shapes];rank=sum(n*(a+b-1)for a,b,n in shapes)
 cost=sum(W);R=C-cost;W.append(R)
 H=[a*b*n for a,b,n in shapes]+[0]
 loc=[]
 for g,(a,b,n) in enumerate(shapes):
  v=a+b;opt=[]
  sides=((a,b,0),(b,a,1)) if a>1 else ((b,a,1),)
  for l,r,j in sides:
   for k in range(1,l+1):
    q=k-F(k*k,v);h=k*r;e=k-F(k*k,l)
    if q>3 or (q>=F(9,4) and h%2):continue
    opt.append((q,F(h,v),h,e if j==0 else F(0),e if j==1 else F(0)))
  loc.append(opt)
 T=set()
 for n in range(4):
  for J in set(tuple(G[i]for i in E)for E in combinations(range(len(G)),n)):
   for rows in product(*(loc[i]for i in J)):
    q=sum(u[0]for u in rows);s=sum(u[1]for u in rows)
    if q>3 or sum(u[2]for u in rows)%2 or (1-s)**2>R*(3-q):continue
    V=[F(0)]*N;E=[F(0)]*(N*2)
    for i,u in zip(J,rows):
     V[i]+=u[1];E[2*i]+=u[3];E[2*i+1]+=u[4]
    T.add((q,tuple(V)+(1-s,),tuple(E)))
 T=sorted(T)
 a0=[];D=N+1
 for j in range(D):a0.append(tuple(int(i==j)for i in range(D)))
 a0.extend(tuple(int(k==i)+sgn*int(k==j)for k in range(D))for i,j in combinations(range(D),2)for sgn in (-1,1))
 a0.extend(ext)
 E=[]
 for a,b,n in shapes:E.extend((n*(9-b)*(a-1),n*(9-a)*(b-1)))
 rhs=[241,*[39*w-h for w,h in zip(W[:-1],H[:-1])],*E]
 V=[[1,*z[:-1],*e]for q,z,e in T]
 for f in a0:
  nn=sum(x*x*y for x,y in zip(f,W));p=dot(f,W);hh=sum(x*x*y for x,y in zip(f,H))
  rhs.extend((9*nn+30*p*p/C-hh,-34*nn-5*p*p/C+hh))
  for row,(_,z,_) in zip(V,T):
   x=dot(f,z)**2;row.extend((x,-x))
 rhs.append(-(9*rank+150+30*cost/C-168))
 for row,(q,_,_) in zip(V,T):row.append(-q)
 return V,rhs,D
