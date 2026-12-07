from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter
E={(0,1),(0,2),(2,3),(0,4),(4,5)}
A=[[2 if i==j else -int(tuple(sorted((i,j))) in E) for j in range(6)] for i in range(6)]
def mul(a,b):return sum(x*y for x,y in zip(a,b))
def inv(A):
 M=[[F(x) for x in r]+[F(i==j) for j in range(6)] for i,r in enumerate(A)]
 for k in range(6):
  j=next(j for j in range(k,6) if M[j][k]);M[k],M[j]=M[j],M[k]
  x=M[k][k];M[k]=[y/x for y in M[k]]
  for i in range(6):
   if i!=k:
    x=M[i][k];M[i]=[a-x*b for a,b in zip(M[i],M[k])]
 return [r[6:] for r in M]
I=inv(A)
R={tuple(int(i==j) for j in range(6)) for i in range(6)}
todo=list(R)
for x in todo:
 for i in range(6):
  fac=mul(A[i],x); y=tuple(a-fac*int(j==i) for j,a in enumerate(x))
  if y not in R:R.add(y);todo.append(y)
cs=[]
for t in product((-1,0,1),repeat=6):
 w=[mul(row,t) for row in I]
 if mul(w,t)==F(4,3):cs.append(t)

C=[u for u in product((-1,1),repeat=5) if u.count(-1)%2==0]
G=[[int(sum(a!=b for a,b in zip(x,y))==2) for y in C] for x in C]
assert len(R)==72 and len(cs)==54 and len(C)==16
def iso(adj):
    def go(prefix,rem):
        i=len(prefix)
        if i==16:return prefix
        for j in rem:
            if all(adj[i][k]==G[j][z] for k,z in enumerate(prefix)):
                result=go(prefix+(j,),tuple(z for z in rem if z!=j))
                if result is not None:return result
        return None
    return go((),tuple(range(16)))
for p in cs:
    rs=sorted(r for r in R if mul(p,r)==1)
    assert len(rs)==16
    adj=[[mul(x,[mul(row,y) for row in A]) for y in rs] for x in rs]
    assert all(adj[i][i]==2 and all(adj[i][j] in (0,1) for j in range(16) if i!=j)
               for i in range(16))
    B=[[0 if i==j else adj[i][j] for j in range(16)] for i in range(16)]
    match=iso(B)
    assert match is not None
    assert len(set(match))==16 and all(B[i][j]==G[match[i]][match[j]] for i in range(16) for j in range(16))
print(f"matched_sections={len(cs)} cube_degree={sum(G[0])}")
assert sum(G[0])==10
import math
chars=[tuple()] + [(i,) for i in range(5)] + list(combinations(range(5),2))
assert len(chars)==16
for I0,J0 in combinations(chars,2):
    assert sum(math.prod(u[i] for i in I0+J0) for u in C)==0
assert all(2*t*t>t*(6-t) for t in range(3,7))
assert 5+5*2<min(33-10,37-10)
print("orthogonal_characters=16 singleton_group_cap=2 common_low_cap=15")
