from itertools import product
from fractions import Fraction as F
from collections import Counter
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def inverse(A):
 n=len(A);M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for c in range(n):
  u=next(i for i in range(c,n) if M[i][c]);M[c],M[u]=M[u],M[c]
  x=M[c][c];M[c]=[v/x for v in M[c]]
  for i in range(n):
   if i!=c:
    x=M[i][c];M[i]=[a-x*b for a,b in zip(M[i],M[c])]
 return [row[n:] for row in M]
for n,d in [(6,3),(7,2)]:
 E={(0,1),(0,2),(2,3),(0,4)}|{(j,j+1) for j in range(4,n-1)}
 A=[[2 if i==j else -int(tuple(sorted((i,j))) in E) for j in range(n)] for i in range(n)]
 scaled=[[int(q*d) for q in row] for row in inverse(A)]
 assert all(dot(row,col)==d*int(i==j) for i,row in enumerate(A) for j,col in enumerate(zip(*scaled)))
 R={tuple(int(i==j) for j in range(n)) for i in range(n)};queue=list(R)
 for x in queue:
  for i in range(n):
   t=dot(A[i],x);y=tuple(a-t*int(i==j) for j,a in enumerate(x))
   if y not in R:R.add(y);queue.append(y)
 counts=Counter();seen=set();cs=[]
 for x in product(range(-2,3),repeat=n):
  v=tuple(dot(row,x) for row in scaled)
  z=dot(x,v)
  counts[z]+=1
  if z==2*d:
   assert all(a%d==0 for a in v);y=tuple(a//d for a in v);assert y in R
   seen.add(y)
   section={r for r in R if dot(x,r)==1}
   assert all(tuple(a-b for a,b in zip(y,r)) in section for r in section)
   cs.append(len(section))
 assert len(R)==len(seen)==(72 if n==6 else 126)
 costs=[z for z in sorted(counts) if z>0]
 assert costs[:3]==([4,6,10] if n==6 else [3,4,7])
 assert set(cs)==({20} if n==6 else {32})
 print(f"E{n}: root_count={len(R)} initial_costs={[str(F(z,d)) for z in costs[:3]]} section={cs[0]} cap={cs[0]//2}")
