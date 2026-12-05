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
R={v for v in R if v[0]==v[1]}
assert len(R)==126
E={v for v in R if dot(v,u)==0}
w=tuple(4**i for i in range(8))
P={v for v in E if dot(v,w)>0}
A=sorted(v for v in P if not any(diff(v,z) in P for z in P))
assert len(A)==6
G=[[dot(x,y)//4 for y in A] for x in A]
H=inv(G);sc=lcm(*(x.denominator for row in H for x in row))
J=[[int(x*sc) for x in row] for row in H]
assert min(x for row in J for x in row)>0
V=sorted(v for v in R if dot(v,u)==4 and v<diff(u,v))
assert len(V)==16
W=[tuple(2*a-b for a,b in zip(v,u)) for v in V]
assert all(v[:2]==(0,0) for v in W)
assert all(sum(v[i]*v[j] for v in W)==64*(i==j) for i,j in product(range(2,8),repeat=2))
D=[[F(dot(a,v),4) for a in A] for v in V]
def rec(v,norm,maximum):
 s=len(v)
 if s==6:
  yield v,norm
  return
 diag=J[s][s]; prev=2*sum(J[s][j]*x for j,x in enumerate(v))
 for x in range(1+isqrt((maximum-norm)//diag)):
  z=norm+diag*x*x+prev*x
  if z>maximum:break
  yield from rec(v+(x,),z,maximum)
for m,e in [(15,68),]:
 lo=2*m+2*e-F(m*m,2)
 tot=0;kept=[]
 for k,nn in rec((),0,4*m*sc):
  norm=F(nn,sc)
  if norm<lo:continue
  if (norm+F(m*m,2))%2:continue
  vk=[F(dot(row,k),sc) for row in J]
  s=[abs(dot(row,vk)) for row in D]
  maxdir=sum(sorted(s,reverse=True)[:m])
  tot+=1
  if maxdir>=norm:kept.append((k,str(norm),str(maxdir)))
 print(m,'lower',lo,'tested',tot,'kept',len(kept))
 print(*kept,sep='\n')

assert kept==[((1,0,0,0,7,0),"115/2","115/2")]
