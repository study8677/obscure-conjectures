"""Dominant weight centers and root slices for the E6/E7 branches."""
from collections import deque
from itertools import product
from sympy import Matrix,Rational
def gram(arms):
 n=1+sum(arms);G=2*Matrix.eye(n);j=1
 for l in arms:
  i=0
  for _ in range(l):
   G[i,j]=G[j,i]=-1;i=j;j+=1
 return G
def roots(G):
 n=G.rows
 R={tuple(int(i==j) for i in range(n)) for j in range(n)}
 Q=deque(R)
 while Q:
  x=Q.popleft()
  for i in range(n):
   y=list(x)
   y[i]-=sum(int(G[i,j])*x[j] for j in range(n))
   y=tuple(y)
   if y not in R:R.add(y);Q.append(y)
 return sorted(R)
if __name__=="__main__":
 for n,arms,max_componentsize in [(6,(2,2,1),27),(7,(2,3,1),31)]:
  G=gram(arms);R=roots(G)
  assert len(R)=={6:72,7:126}[n]
  A=G.inv()
  print('E'+str(n),'det',G.det(),len(R),'roots')
  for q in product(range(3),repeat=n):
   if not any(q):continue
   qv=Matrix(q)
   v=(qv.T*A*qv)[0]
   if v>Rational(max_componentsize+10,16):continue
   L=[r for r in R if sum(a*b for a,b in zip(q,r))==1]
   print(q,'norm',v,'min size',max(11,int(__import__('sympy').ceiling(16*v-10))),'slice',len(L))
