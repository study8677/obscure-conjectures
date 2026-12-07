from itertools import combinations,product
from collections import Counter,defaultdict
P=(2,2,0,0,0,0,0,0)
roots=[]
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  r=tuple(a if k==i else b if k==j else 0 for k in range(8))
  if sum(x*y for x,y in zip(P,r))==4:roots.append(r)
for r in product((-1,1),repeat=8):
 if r.count(-1)%2==0 and sum(x*y for x,y in zip(P,r))==4:roots.append(r)
roots=sorted(roots)
pairs=[(r,tuple(a-b for a,b in zip(P,r))) for r in roots if r<tuple(a-b for a,b in zip(P,r))]
from fractions import Fraction as F
A=[sum(1<<j for j,(v,z) in enumerate(pairs) if j!=i and sum(a*b for a,b in zip(u,v))==4) for i,(u,w) in enumerate(pairs)]
def rank(M):
 # Exact fraction calculation on eight columns.
 M=[list(map(F,x)) for x in M];k=0
 for c in range(8):
  v=next((j for j in range(k,len(M)) if M[j][c]),None)
  if v is None:continue
  M[k],M[v]=M[v],M[k]
  for j in range(k+1,len(M)):
   a=M[j][c]/M[k][c]
   M[j]=[u-a*v for u,v in zip(M[j],M[k])]
  k+=1
 return k

def dot(x,y):return sum(a*b for a,b in zip(x,y))
E8=[]
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  E8.append(tuple(a if k==i else b if k==j else 0 for k in range(8)))
for r in product((-1,1),repeat=8):
 if r.count(-1)%2==0:E8.append(r)
ix={r:i for i,pair in enumerate(pairs) for r in pair}
moves=[]
for v in E8:
 if dot(v,P):continue
 if v>tuple(-a for a in v):continue
 mv=[]
 for r,t in pairs:
  q=dot(v,r);assert q%4==0
  mv.append(ix[tuple(a-q//4*b for a,b in zip(r,v))])
 moves.append(mv)
from sys import argv
k=int(argv[1]);k2=28-k
good={}
allmask=(1<<28)-1
for rm in combinations(range(28),k):
 mask=allmask^sum(1<<i for i in rm)
 J=[i for i in range(28) if mask>>i&1]
 deg=[(A[i]&mask).bit_count() for i in J]
 if k2%2==0:
  if len({d%2 for d in deg})==1:good[rm]=(mask,0)
  continue
 fl=sum((d%2)<<i for i,d in zip(J,deg))
 deg=[((A[i]^fl^(mask if fl>>i&1 else 0))& mask & ~(1<<i)).bit_count() for i in J]
 if min(deg)>=6:good[rm]=(mask,fl)
all_good=set(good); remain=set(good)
print(k,len(remain),flush=True)
while remain:
 seed=min(remain);Q=[seed]; seen={seed}
 for a in Q:
  for mv in moves:
   b=tuple(sorted(mv[i] for i in a))
   assert b in all_good
   if b not in seen:Q.append(b); seen.add(b)
 print(seed,len(seen),good[seed],flush=True);remain-=seen
