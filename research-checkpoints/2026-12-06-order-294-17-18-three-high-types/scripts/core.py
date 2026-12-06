from itertools import product,combinations_with_replacement
from fractions import Fraction as F
from common import read,verify

def inv(G):
 R=[list(map(F,r))+[F(i==j)for j in range(len(G))]for i,r in enumerate(G)]
 for a in range(len(G)):
  z=R[a][a];R[a]=[x/z for x in R[a]]
  for b in range(len(G)):
   if a==b:continue
   z=R[b][a];R[b]=[x-z*y for x,y in zip(R[b],R[a])]
 return [r[len(G):]for r in R]
def construct(r,W):
 G=[[5 if i==j else -1 for i in range(r)]for j in range(r)]
 for k,w in enumerate(W):
  G[2*k][2*k+1]=G[2*k+1][2*k]=w
 A=inv(G)
 P=[]
 for x in product(range(-1,5),repeat=r):
  y=sum(A[i][j]*x[i]*x[j]for i in range(r)for j in range(r))
  if y==4 or (r<5 and y<4):P.append(x)
 t=[(1,0,*x)for x in zip(*G)]+[(0,1,*x)for x in P]
 ix=[(i,j)for i in range(r)for j in range(i,r)]
 T=tuple(zip(*[(a,b,*x,*(x[i]*x[j]for i,j in ix))for a,b,*x in t]))
 v=[124,170,*([0]*r),*(260*G[i][j]for i,j in ix)]
 return T,v,len(P)
ledger=read('core-dual.jsonl',lambda x:(x[0],tuple(x[1])))
assert len(ledger)==46
for r in range(3,6):
 for k in range(r//2+1):
  for W in combinations_with_replacement(range(5),k):
   A,b,N=construct(r,W)
   if r in (3,4) and not W:continue
   verify(A,b,r,ledger.pop((r,W)))
assert not ledger
print('High-type frame: 46 eliminated; only three or four types, pair dot -1.')
