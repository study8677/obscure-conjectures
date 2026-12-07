from fractions import Fraction as F
from itertools import combinations,product
C=F(25,3)
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
B=[(a,b)for a in range(2,10)for b in range(a,10,2)if a+b>=8]
S=(7,9,11,13)
CP=(4,5,6)
P=[]
def ordinary(a,b):
 v=a+b;q=[]
 for l,r,j in (((a,b,0),(b,a,1)) if a>1 else ((b,a,1),)):
  for k in range(1,l+1):
   g=k-F(k*k,v);n=k*r
   if g>3 or (g>=F(9,4) and n%2):continue
   e=k-F(k*k,l)
   q.append((g,F(n,v),n,e if j==0 else F(0),e if j==1 else F(0),0,k if j==0 or a==1 else -k))
 w=F(a*b,v);theta=(2*b+39*w-b+w*8*(b-1)-9*b-30*w/C)/25 if a==1 else F(0)
 return (a*b,v-1,w,theta,((9-b)*(a-1),(9-a)*(b-1)),q,'star' if a==1 else 'bip',a,b)
def cock(k):
 q=[(F(1),F(1),2*k,F(0),F(0),0,1),(F(k+1,4),F(1,2),k,F(1),F(0),1,2)]
 return (2*k,k+1,F(1),F(97,125),(28,0),q,'cp',k,0)
P=[ordinary(a,b)for a,b in B]+[ordinary(1,b)for b in S]+[cock(k)for k in CP]
def candidates(n=84,c=C,t=F(6),z=0,v=(),nb=0,nc=0):
 if not n:
  if nb and nc:yield v
  return
 for i in range(z,len(P)):
  h,_,w,t0,*_=P[i]
  if h<=n and w<=c and t0<=t:
   yield from candidates(n-h,c-w,t-t0,i,(*v,i),nb+int(P[i][6]=='bip'),nc+int(P[i][6]=='cp'))
def model(c,ext=()):
 from collections import Counter
 shapes=list(sorted(Counter(c).items()))
 N=len(shapes);G=[i for i,(_,n) in enumerate(shapes)for _ in range(n)]
 W=[n*P[i][2]for i,n in shapes];rank=sum(n*P[i][1]for i,n in shapes)
 cost=sum(W);R=C-cost;W.append(R)
 H=[n*P[i][0]for i,n in shapes]+[0];signs={}
 loc=[P[i][5]for i,_ in shapes];T=set()
 for n in range(4):
  for J in set(tuple(G[i]for i in E)for E in combinations(range(len(G)),n)):
   for rows in product(*(loc[i]for i in J)):
    if {P[shapes[i][0]][7]for i,u in zip(J,rows) if P[shapes[i][0]][6]=='cp' and u[5]} >= {4,6}:continue
    q=sum(u[0]for u in rows);s=sum(u[1]for u in rows)
    if q>3 or sum(u[2]for u in rows)%2 or (1-s)**2>R*(3-q):continue
    V=[F(0)]*N;E=[F(0)]*(N*2)
    for i,u in zip(J,rows):
     V[i]+=u[1];E[2*i]+=u[3];E[2*i+1]+=u[4]
    t=(q,tuple(V)+(1-s,),tuple(E))
    T.add(t)
    sig=[[]for _ in shapes]
    for i,u in zip(J,rows):sig[i].append(u[6])
    z=tuple(tuple(sorted(a)+[0]*(shapes[i][1]-len(a)))for i,a in enumerate(sig))
    signs.setdefault(t,set()).add(z)
 T=sorted(T)
 a0=[];D=N+1
 for j in range(D):a0.append(tuple(int(i==j)for i in range(D)))
 a0.extend(tuple(int(k==i)+sgn*int(k==j)for k in range(D))for i,j in combinations(range(D),2)for sgn in (-1,1))
 a0.extend(ext)
 E=[n*w for i,n in shapes for w in P[i][4]]
 rhs=[241,*[39*w-h for w,h in zip(W[:-1],H[:-1])],*E]
 V=[[1,*z[:-1],*e]for q,z,e in T]
 for f in a0:
  nn=sum(x*x*y for x,y in zip(f,W));p=dot(f,W);hh=sum(x*x*y for x,y in zip(f,H))
  rhs.extend((9*nn+30*p*p/C-hh,-34*nn-5*p*p/C+hh))
  for row,(_,z,_) in zip(V,T):
   x=dot(f,z)**2;row.extend((x,-x))
 rhs.append(-(9*rank+150+30*cost/C-168))
 for row,(q,_,_) in zip(V,T):row.append(-q)
 return V,rhs,D,T,[signs[t]for t in T],shapes,R
