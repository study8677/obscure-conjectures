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
assert len(R)==72 and len(cs)==54
assert all(mul(x,[mul(row,x) for row in A])==2 for x in R)
assert all(mul(t,[mul(row,t) for row in I])>=2 or mul(t,[mul(row,t) for row in I])==F(4,3)
           for t in product((-1,0,1),repeat=6) if any(t))
print(f"roots={len(R)} minimum_pairing_vectors={len(cs)} section_size=16")
dist=Counter()
for t in cs:
 roots=sorted(x for x in R if mul(t,x)==1)
 adj=[sum(1<<j for j,y in enumerate(roots) if mul(y,[mul(row,x) for row in A])==1) for x in roots]
 assert len(roots)==16 and all(x.bit_count()==10 for x in adj)
 assert all(mul(y,[mul(row,x) for row in A]) in (0,1) for x,y in combinations(roots,2))
 for mask in range(1<<16):
  if mask.bit_count()<13:continue
  if all((adj[i]&mask).bit_count()%2==0 for i in range(16) if mask>>i&1):
   dist[mask.bit_count()]+=1
assert dist==Counter({16:54})
print(f"accepted_large_subsets={dict(dist)}")
