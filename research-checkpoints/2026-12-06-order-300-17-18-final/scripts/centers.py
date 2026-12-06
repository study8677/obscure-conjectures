from itertools import combinations,product
from collections import Counter
def roots():
 R=[]
 for i,j in combinations(range(8),2):
  for a,b in product((-2,2),repeat=2):
   r=[0]*8;r[i]=a;r[j]=b;R.append(tuple(r))
 for r in product((-1,1),repeat=8):
  if sum(r)%4==0:R.append(r)
 assert len(R)==240
 return R
def ctr():
 def visit(V,cap,last,parity):
  if len(V)==8:
   M=tuple(V)
   if sum(M)%4==0 and any(M):yield M
   if M[-1]>0:
    M=M[:-1]+(-M[-1],)
    if sum(M)%4==0:yield M
   return
  for a in range(parity,last+1,2):
   # nondecreasing positive enumeration; sign stored on greatest last
   if a*a*(8-len(V))>cap:break
   yield from visit([*V,a],cap-a*a,last,parity) if False else visit2([*V,a],cap-a*a,a,parity)
 def visit2(V,cap,lo,p):
  if len(V)==8:
   M=tuple(V)
   if sum(M)%4==0 and any(M):yield M
   if M[0]>0:
    M=M[:-1]+(-M[-1],)
    if sum(M)%4==0:yield M
   return
  for a in range(lo,8,2):
   if a*a*(8-len(V))>cap:break
   yield from visit2([*V,a],cap-a*a,a,p)
 return list(visit2([],60,0,0))+list(visit2([],60,1,1))
if __name__=='__main__':
 R=roots();C=ctr();assert len(set(C))==len(C)
 print(len(C))
 for w in C:
  S=[r for r in R if sum(a*b for a,b in zip(r,w))==4]
  m=max((sum(sum(a*b for a,b in zip(r,q))==4 for q in S)for r in S),default=0)
  print(sum(a*a for a in w),len(S),m,*w)
