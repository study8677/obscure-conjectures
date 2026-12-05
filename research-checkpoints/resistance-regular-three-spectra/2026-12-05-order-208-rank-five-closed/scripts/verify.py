from itertools import combinations,product
from fractions import Fraction as F
from math import lcm,isqrt
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def inv(a):
 n=len(a);a=[list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(a)]
 for j in range(n):
  k=next(k for k in range(j,n) if a[k][j])
  a[j],a[k]=a[k],a[j]
  a[j]=[x/a[j][j] for x in a[j]]
  for i in range(n):
   if i!=j:a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
 return [r[n:] for r in a]
R=set()
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  r=[0]*8;r[i]=a;r[j]=b;R.add(tuple(r))
R.update(v for v in product((-1,1),repeat=8) if v.count(-1)%2==0)
u=(2,2,0,0,0,0,0,0)
E={v for v in R if dot(v,u)==0}
w=tuple(4**i for i in range(8))
P={v for v in E if dot(v,w)>0}
A=sorted(v for v in P if not any(diff(v,z) in P for z in P))
assert len(A)==7
G=[[dot(x,y)//4 for y in A] for x in A]
H=inv(G);sc=lcm(*(x.denominator for row in H for x in row))
J=[[int(x*sc) for x in row] for row in H]
assert min(x for row in J for x in row)>0
V=sorted(v for v in R if dot(v,u)==4 and v<diff(u,v))
assert len(V)==28
D=[[F(dot(a,v),4) for a in A] for v in V]
def rec(v,norm,maximum):
 s=len(v)
 if s==7:
  yield v,norm
  return
 diag=J[s][s]; prev=2*sum(J[s][j]*x for j,x in enumerate(v))
 for x in range(1+isqrt((maximum-norm)//diag)):
  z=norm+diag*x*x+prev*x
  if z>maximum:break
  yield from rec(v+(x,),z,maximum)
for m,e in [(19,125),(20,133)]:
 lo=2*m+2*e-F(m*m,2)
 tot=0;kept=[]
 for k,nn in rec((),0,6*m*sc):
  norm=F(nn,sc)
  if norm<lo:continue
  if (norm+F(m*m,2))%2:continue
  vk=[F(dot(row,k),sc) for row in J]
  s=[abs(dot(row,vk)) for row in D]
  maxdir=sum(sorted(s,reverse=True)[:m])
  tot+=1
  if maxdir>=norm:kept.append((k,str(norm),str(maxdir)))
 print(m,'lower',lo,'tested',tot,'kept',len(kept))
 assert not kept
 print(*kept,sep='\n')

from math import comb
k=5; T=200; degree=24; mixed_cap=15
shapes=[]
for a in range(1,21//2+1):
 b=21-a
 if b<a or b>20:continue
 # The base is bipartite and any large-end attachment needs odd weight at most 18.
 E=comb(a-1,2)+comb(b-1,2)
 if E<T-k*mixed_cap:continue
 assert b>=18 and (not b%2 or b>18) and a<13
 shapes.append((a,b))
 ordinary=[r for r in range(1,min(b,16)+1) if r-F(r*r,b+1)<=3]
 small=[r for r in ordinary if r<=3]
 big=[r for r in ordinary if r>3]
 tmax=0 if not big else (b-1)*(18-(b-2))//(min(big)-1)
 cap=max(t*15+(k-t)*(max(small)+a-2)+comb(k-t,2) for t in range(tmax+1))
 assert cap<T-E
 print("degree 24, k=5:",a,b,"mixed triangle cap",cap,"required",T-E)
assert shapes==[(1,20),(2,19),(3,18)]
assert degree-k>16  # no marked attachment by the high nonedge cap
k=10; m=20; T=337
c_bound=k*m
second_sum_cap=k*21
e_min=T-(c_bound+second_sum_cap)//2
assert e_min==132
assert c_bound==200 and m+1==21
assert m+1>20  # at e=132 all masks full, violating the low-pair codegree cap
print("degree 30, k=10: e>=133; E8 screen excludes this.")
upper=F(32*136*72,208)
required=12*136
assert required>upper
print("degree 30 spectrum excluded:",required,">",upper)
