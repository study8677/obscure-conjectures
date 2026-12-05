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

def scaled(k):
 vk=[F(dot(row,k),sc) for row in J]
 z=[2*sum(a*x[i] for a,x in zip(vk,A)) for i in range(8)]
 if any(t.denominator!=1 for t in z):return None
 return tuple(map(int,z))
for v in V:print(*(2*x-y for x,y in zip(v,u)))
import sys
m=int(sys.argv[1]);e=int(sys.argv[2]);lo=2*m+2*e-F(m*m,2)
q=[]
for k,nn in rec((),0,6*m*sc):
 norm=F(nn,sc)
 if norm<lo or (norm+F(m*m,2))%2:continue
 z=scaled(k)
 if z is None:continue
 assert dot(z,z)==16*norm
 if sum(sorted((abs(dot(z,tuple(2*x-y for x,y in zip(v,u)))) for v in V),reverse=True)[:m])>=dot(z,z):q.append(z)
print(len(q))
for z in q:print(*z)
