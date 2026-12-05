from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter

def systems(N,U,M):
 def nn(a,b):return N*(a[0]*b[0]+a[1]*b[1])-t*(a[0]*b[1]+a[1]*b[0])
 for t in range(1-N,N):
  dd=N*N-t*t
  B=[(N,t),(t,N)]
  P=[(x,y) for x,y in product(range(-N,N+1),repeat=2)
     if nn((x,y),(x,y))==N*dd]
  assert all(x in P for x in B)
  P=[x for x in P if x not in B]
  def clique(P,S):
   if not P:yield S;return
   for j,x in enumerate(P):
    if not j:yield S   # Enumerate every clique, including the empty choice.
    yield from clique([y for y in P[j+1:] if nn(x,y)%dd==0],S+[x])
  hist=Counter();solutions=[]
  for S0 in clique(P,B):
   hist[len(S0)]+=1
   assert len(S0)<=8
   cap0={x:min([45]+[128//(16-nn(x,y)//dd) for y in S0 if nn(x,y)//dd < -8]) for x in S0}
   if sum(cap0.values())<M:continue
   S0=sorted(S0,key=lambda v:(-cap0[v],v))
   caps=[cap0[x] for x in S0]
   rows=[]
   for f,z in [(lambda x,y:1,M),(lambda x,y:x,0),(lambda x,y:y,0),
               (lambda x,y:x*x,U*N),(lambda x,y:x*y,U*t),(lambda x,y:y*y,U*N)]:
    rows.append([F(f(*v)) for v in S0]+[F(z)])
   n=len(S0);r=0; piv=[]
   for j in range(n):
    k=next((k for k in range(r,len(rows)) if rows[k][j]),None)
    if k is None:continue
    rows[r],rows[k]=rows[k],rows[r];piv.append(j)
    rows[r]=[x/rows[r][j] for x in rows[r]]
    for i in range(len(rows)):
     if i!=r:rows[i]=[x-rows[i][j]*y for x,y in zip(rows[i],rows[r])]
    r+=1
   if any(row[-1] and not any(row[:-1]) for row in rows):continue
   free=[x for x in range(n) if x not in piv]
   for v in product(*(range(1,caps[q]+1) for q in free)):
    val=[None]*n
    for j,v0 in zip(free,v):val[j]=v0
    ok=True
    for i,j in enumerate(piv):
     x=rows[i][-1]-sum(rows[i][q]*val[q] for q in free)
     if x.denominator!=1 or x<1 or x>caps[j]:ok=False;break
     val[j]=int(x)
    if ok:
     solutions.append((S0,val,[tuple(nn(x,y)//dd for y in S0) for x in S0]))
  print(N,t,sorted(hist.items()),len(solutions))
  if solutions:
   for s in solutions[:3]:print(s)
   yield t,solutions

solutions=list(systems(16,1080,135))
assert len(solutions)==1 and solutions[0][0]==-8 and len(solutions[0][1])==1
S,counts,G=solutions[0][1][0]
assert counts==[45]*3
assert all(G[i][j]==(16 if i==j else -8) for i,j in product(range(3),repeat=2))
print("The rank-two norm-16 spectrum has only the 45+45+45 triangular profile.")
