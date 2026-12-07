"""Exact orbit and low-projection replay for minimum-cost E8 with 24 highs."""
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
def inverse(A):
 n=len(A);M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for c in range(n):
  j=next(j for j in range(c,n) if M[j][c]);M[c],M[j]=M[j],M[c];z=M[c][c];M[c]=[x/z for x in M[c]]
  for i in range(n):
   if i!=c:
    z=M[i][c];M[i]=[a-z*b for a,b in zip(M[i],M[c])]
 return [r[n:] for r in M]
good=set()
for rm in combinations(range(28),4):
 J=[i for i in range(28) if i not in rm];mask=sum(1<<i for i in J)
 if len({(A[i]&mask).bit_count()%2 for i in J})==1:good.add(rm)
all_good=good.copy()
while good:
 seed=min(good);Q=[seed]; seen={seed}
 for a in Q:
  for mv in moves:
   v=tuple(sorted(mv[i] for i in a))
   assert v in all_good
   if v not in seen:Q.append(v); seen.add(v)
 assert seed == (0,1,10,11) and len(seen) == 315
 good -= seen
assert len(all_good)==315 and len(moves)==63

J=[i for i in range(28) if i not in (0,1,10,11)]
selected=[P]
for j in J:
 if rank(selected+[pairs[j][0]])>len(selected):selected.append(pairs[j][0])
I=inverse(selected)
opts=((0,0),(2,0),(0,2),(-2,2))
rows=[tuple(dot(pairs[j][0],c) for c in zip(*I)) for j in J]
from math import lcm
rows=[(d, tuple(int(d*x) for x in row)) for row in rows
      for d in [lcm(*(x.denominator for x in row))]]
assert len(selected)==8
result={}
for choices in product(opts,repeat=7):
 xs=(0,)+tuple(v[0] for v in choices)
 ys=(2,)+tuple(v[1] for v in choices)
 cand=None
 for den,row in rows:
  a,b=dot(row,xs),dot(row,ys)
  if any((a,b)==(den*c,den*d) for c,d in opts):continue
  C={F(den*c-a,b-den*d) for c,d in opts if b!=den*d}
  cand = C if cand is None else C&cand
  if not cand:break
 if cand is None:cand={F(1),F(2)}
 for s in cand:
  if s<=0 or s*s>6:continue
  y=tuple(dot(row,[a+b*s for a,b in zip(xs,ys)]) for row in I)
  q=dot(y,y)
  if q>3 or q>=2*s:continue
  mask0=mask1=0
  for i,j in enumerate(J):
   a,b=pairs[j];ev=dot(a,y);ec=dot(b,y)
   if ev not in (0,2):mask1|=1<<i
   if ec not in (0,2):mask0|=1<<i
  assert not mask0&mask1
  result[y]=(s,q,mask0,mask1)

def valid(b):
 z=sum(1<<j for i,j in enumerate(J) if b>>i&1)
 mask=sum(1<<j for j in J)
 deg=[((A[j]^z^(mask if (z>>j&1) else 0))&mask&~(1<<j)).bit_count() for j in J]
 return min(deg)>=6 and all(d%2==0 for d in deg)

raw=Counter((s,q) for s,q,a,b in result.values())
assert raw==Counter({(F(1,2),F(1,2)):48,(F(3,2),F(3,2)):48,
                     (F(3,2),F(2)):576,(F(3,2),F(5,2)):192,(F(2),F(2)):1})
by_mask=defaultdict(list)
p=tuple(F(c,2) for c in P)
for v,(s,q,a,b) in result.items():
 if s==2:
  assert v==p and q==2 and a==b==0
  continue
 assert a^b==(1<<len(J))-1
 if valid(b):
  assert (s,q)==(F(3,2),F(2))
  by_mask[b].append(v)
assert len(by_mask)==72
for b,vs in by_mask.items():
 assert len(vs)==8
 unit=[tuple(x-y for x,y in zip(p,v)) for v in vs]
 assert all(dot(x,y)==int(i==j) for i,x in enumerate(unit) for j,y in enumerate(unit))
 edges=set()
 for i,j in enumerate(J):
  y=pairs[j][b>>i&1]
  z=[dot(y,x)/2 for x in unit]
  assert z.count(1)==2 and z.count(0)==6
  edges.add(tuple(k for k,v in enumerate(z) if v==1))
 assert len(edges)==24

def bound(M, deficit):
 return (4*M-deficit-72-F((M-9)*2*M,325))/(M-14)
assert [bound(M,d) for M in (35,39) for d in (10,2)] == [
 F(262,105), F(302,105), F(334,125), F(374,125)]
from pathlib import Path
import json
summary={
 "omission_orbit": len(all_good),
 "root_reflections": len(moves),
 "raw_types": {f"{s},{q}":k for (s,q),k in sorted(raw.items())},
 "ordinary_masks": len(by_mask),
 "orthonormal_sites_per_mask": 8,
 "trace_bounds": [[M,str(bound(M,10)),str(bound(M,2))] for M in (35,39)],
}
assert json.loads((Path(__file__).resolve().parents[1]/"certificate.json").read_text())==summary
print("PASS:", summary)
