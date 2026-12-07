from fractions import Fraction as F
from itertools import combinations,product
S=(7,9,11,13); C=F(25,3)
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def counts(rem,i=0):
 if i==4:
  if rem==0:yield ()
  return
 for n in range(rem//S[i]+1):
  for z in counts(rem-n*S[i],i+1):yield (n,*z)
def startr(s):
 w=F(s,s+1)
 return (2*s+39*w-s+8*(s-1)*w-9*s-30*w/C)/25
profiles=[]
for a in range(2,10):
 for b in range(a,10,2):
  if a+b<8:continue
  for n in counts(84-a*b):
   if not any(n):continue
   if F(a*b,a+b)+sum(x*F(s,s+1)for s,x in zip(S,n))>C:continue
   if sum(x*startr(s) for s,x in zip(S,n))>6:continue
   profiles.append((a,b,*n))
def model(c,extra=()):
 a,b,*n=c
 v=a+b
 shapes=[(a,b,1),*((1,s,x) for s,x in zip(S,n)if x)]
 groups=len(shapes); dim=groups+1
 W=[m*F(i*j,i+j)for i,j,m in shapes];W.append(C-sum(W));R=W[-1]
 H=[i*j*m for i,j,m in shapes]+[0]
 hv=[(F(0),F(0),0,F(0),F(0))]
 local=[hv[:]]
 for i,j,m in shapes:
  if i>1:
   idx=len(local)-1
   # One side produces e0 or e1.
   z=[]
   for left,right,sg in ((i,j,0),(j,i,1)):
    for k in range(1,left+1):
     q=k-F(k*k,i+j)
     if q>3:continue
     e=k-F(k*k,left)
     z.append((q,F(k*right,i+j),k*right,e if sg==0 else F(0),e if sg==1 else F(0),k if sg==0 else -k))
   local[idx]=z
  else:
   local.append([(k-F(k*k,j+1),F(k,j+1),k,k-F(k*k,j),F(0),k)for k in range(1,j+1)if k-F(k*k,j+1)<=3])
 assert len(local)==groups
 allgroups=[g for g,(_,_,m) in enumerate(shapes)for _ in range(m)]
 T=set();codes={}
 for t in range(4):
  for J in set(tuple(allgroups[x]for x in e)for e in combinations(range(len(allgroups)),t)):
   for slots in product(*(local[j]for j in J)):
    q=sum(z[0]for z in slots);s=sum(z[1]for z in slots);k=sum(z[2]for z in slots)
    if q>3 or k%2 or (1-s)**2>R*(3-q):continue
    if any(z[0]>=F(9,4) and z[2]%2 for z in slots):continue
    charge=[F(0)]*groups;en=[F(0)]*dim
    for i,row in zip(J,slots):
     charge[i]+=row[1]
     en[i+1]+=row[3]
     if i==0:en[0]+=row[4]
    u=(q,tuple(charge)+(F(1)-s,),tuple(en))
    T.add(u)
    sig=[[] for _ in shapes]
    for i,t0 in zip(J,slots):sig[i].append(t0[5])
    t1=tuple(tuple(sorted(z)+[0]*(shapes[k][2]-len(z))) for k,z in enumerate(sig))
    codes.setdefault(u,set()).add(t1)
 T=sorted(T)
 E=[(9-a)*(b-1),(9-b)*(a-1),*(m*8*(j-1)for i,j,m in shapes[1:])]
 rhs=[241,*[39*w-h for w,h in zip(W[:-1],H[:-1])],*E]
 dirs=[tuple(int(i==j)for j in range(dim))for i in range(dim)]
 dirs.extend(tuple(int(k==i)+u*int(k==j)for k in range(dim))for i,j in combinations(range(dim),2)for u in(-1,1))
 dirs.extend(extra)
 V=[[1,*s[:-1],*e]for q,s,e in T]
 for d in dirs:
  N=sum(x*x*y for x,y in zip(d,W));D=dot(d,W);hh=sum(x*x*y for x,y in zip(d,H))
  rhs.extend((9*N+30*D*D/C-hh,-34*N-5*D*D/C+hh))
  for v0,(_,s,_) in zip(V,T):
   g=dot(d,s)**2;v0.extend((g,-g))
 rank=sum(m*(i+j-1)for i,j,m in shapes);cost=sum(W[:-1])
 rhs.append(-(9*rank+150+30*cost/C-168))
 for v0,(q,s,e) in zip(V,T):v0.append(-q)
 return V,rhs,groups+1,T,[codes[u]for u in T],shapes,R
