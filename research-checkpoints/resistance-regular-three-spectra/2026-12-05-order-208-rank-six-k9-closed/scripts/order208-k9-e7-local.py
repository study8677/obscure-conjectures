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

m=15
k=(1,0,0,0,7,0)
vk=[F(dot(row,k),sc) for row in J]
z=tuple(2*sum(x[i]*a for x,a in zip(A,vk)) for i in range(8))
W=[tuple(2*a-b for a,b in zip(v,u)) for v in V]

rng=sorted((abs(dot(w,z)) for w in W),reverse=True)
target=dot(z,z)
assert sum(rng[:-1])==target
M=[]
for i in range(16):
 if abs(dot(W[i],z))!=rng[-1]:continue
 P=[]
 for j,w in enumerate(W):
  if j==i:continue
  q=dot(w,z);assert q!=0
  v=tuple((a+(b if q>0 else -b))//2 for a,b in zip(u,w))
  P.append(v)
 assert tuple(sum(2*v[i]-u[i] for v in P) for i in range(8))==z
 M.append(P)
# Positive simple system and inverse for the full E7.
E7=R
P={v for v in E7 if dot(v,tuple(4**i for i in range(8)))>0}
A=sorted(v for v in P if not any(diff(v,r) in P for r in P))
assert len(A)==7
G=[[dot(a,b)//4 for b in A] for a in A];H=inv(G)
def ainner(a):
 return [F(dot(v,a),4) for v in A]
def mul(x):
 return [dot(r,x) for r in H]
dom=[k for k in product(*(range(1+isqrt(int(3//H[i][i]))) for i in range(7)))
     if dot(k,mul(k))<=3]
duals=set(dom);todo=list(dom)
while todo:
 k=todo.pop()
 for i in range(7):
  v=tuple(x-k[i]*G[i][j] for j,x in enumerate(k))
  if v not in duals:duals.add(v);todo.append(v)
sc=lcm(*(x.denominator for row in H for x in row))
print(len(M))
for j,high in enumerate(M):
 candidates=[]
 au=mul(ainner(u));Ahigh=[mul(ainner(x)) for x in high]
 for k in sorted(duals):
  if dot(au,k)!=1:continue
  bits=[dot(k,a) for a in Ahigh]
  if not all(x in (0,1) for x in bits):continue
  norm=dot(k,mul(k))
  candidates.append((k,sum(1<<j for j,x in enumerate(bits) if x),int(sc*(3-norm))))
 print("E7",j,1,15,len(candidates),sc,0)
 print(*(sum(1<<i for i,y in enumerate(high) if dot(x,y)==4) for x in high))
 print(*[0]*15)
 for k,mask,diag in candidates: print((1<<15)-1,mask,diag)
 for k,_,_ in candidates:print(*(int(sc*dot(k,mul(l))) for l,_,_ in candidates))
