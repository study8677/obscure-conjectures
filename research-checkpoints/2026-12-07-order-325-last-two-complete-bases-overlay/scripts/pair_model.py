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
for (a,b),(c,d) in combinations_with_replacement(B,2):
 if a*b+c*d>84:continue
 for ns in stars(84-a*b-c*d):
  if F(a*b,a+b)+F(c*d,c+d)+sum(u*F(s,s+1)for u,s in zip(ns,S))>C:continue
  if sum(u*startr(s)for u,s in zip(ns,S))>6:continue
  profiles.append((a,b,c,d,*ns))

def model(p,ext=()):
 a,b,c,d,*ns=p
 shapes=[(a,b,1),(c,d,1)]+[(1,s,n)for s,n in zip(S,ns)if n]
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
    opt.append((q,F(h,v),h,e if j==0 else F(0),e if j==1 else F(0),k if j==0 or a==1 else -k))
  loc.append(opt)
 T=set();codes={}
 for n in range(4):
  for J in set(tuple(G[i]for i in E)for E in combinations(range(len(G)),n)):
   for rows in product(*(loc[i]for i in J)):
    q=sum(u[0]for u in rows);s=sum(u[1]for u in rows)
    if q>3 or sum(u[2]for u in rows)%2 or (1-s)**2>R*(3-q):continue
    V=[F(0)]*N;E=[F(0)]*(N*2)
    for i,u in zip(J,rows):
     V[i]+=u[1];E[2*i]+=u[3];E[2*i+1]+=u[4]
    u=(q,tuple(V)+(1-s,),tuple(E))
    T.add(u)
    sig=[[]for _ in shapes]
    for i,t0 in zip(J,rows):sig[i].append(t0[5])
    t1=tuple(tuple(sorted(z)+[0]*(shapes[k][2]-len(z)))for k,z in enumerate(sig))
    codes.setdefault(u,set()).add(t1)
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
 return V,rhs,D,T,[codes[u]for u in T],shapes,R
