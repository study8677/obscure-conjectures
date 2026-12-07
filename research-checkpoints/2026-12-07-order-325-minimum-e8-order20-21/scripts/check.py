"""Exact orbit and low-projection replay for minimum-cost E8 with 20 or 21 highs."""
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
def scan20(om):
 J=[i for i in range(28) if i not in om]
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
 assert raw==Counter({(F(1,2),F(1,2)):40,(F(3,2),F(3,2)):40,
                      (F(3,2),F(2)):576,(F(3,2),F(5,2)):320,(F(2),F(2)):1})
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
 assert len(by_mask) in (40,72)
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
  assert len(edges)==20

 return {"deficit_masks":len(by_mask), "raw_deficits":sum(raw.values())}

def omission_orbits(k):
 n=28-k
 good={}
 allmask=(1<<28)-1
 for rm in combinations(range(28),k):
  mask=allmask ^ sum(1<<i for i in rm)
  J=[i for i in range(28) if mask>>i&1]
  d=[(A[i]&mask).bit_count() for i in J]
  if n%2==0:
   if len({v%2 for v in d})==1:good[rm]=(J,0)
   continue
  fl=sum((v%2)<<i for i,v in zip(J,d))
  d=[((A[i]^fl^(mask if fl>>i&1 else 0))&mask&~(1<<i)).bit_count() for i in J]
  if min(d)>=6 and all(v%2==0 for v in d):good[rm]=(J,fl)
 remain=set(good)
 while remain:
  seed=min(remain); queue=[seed]; seen={seed}
  for a in queue:
   for mv in moves:
    b=tuple(sorted(mv[i] for i in a))
    assert b in good
    if b not in seen:
     seen.add(b);queue.append(b)
  yield seed,len(seen),good[seed]
  remain-=seen

def scan21(J,fl):
 V=[pairs[i][fl>>i&1] for i in J]
 active=[]
 for x in V:
  if rank(active+[x])>len(active):active.append(x)
 if len(active)!=8:
  assert len(active)==7
  return {"rank":7}
 I=inverse(active)
 unit=[]
 for bits in product((0,2),repeat=8):
  # A full-rank orientation can be recognized by eight projections
  # with squared norm one and p-dot 1/2, regardless of other lows.
  y=tuple(dot(row,bits) for row in I)
  if dot(y,y)!=1 or dot(P,y)!=1:continue
  if any(dot(r,y) not in (0,2) for r in V):continue
  unit.append(y)
 assert len(unit)==8
 assert all(dot(x,y)==int(i==j) for i,x in enumerate(unit) for j,y in enumerate(unit))
 edges=set()
 for r in V:
  graphcoords=[dot(r,x)/2 for x in unit]
  assert sorted(graphcoords)==[0]*6+[1]*2
  edges.add(tuple(i for i,x in enumerate(graphcoords) if x==1))
 assert len(edges)==21
 return {"rank":8,"ordinary_sites":8}

from pathlib import Path
import json
answer={}
for k in (7,8):
 rows=[]
 for om,count,(J,fl) in omission_orbits(k):
  finding=scan21(J,fl) if k==7 else scan20(om)
  rows.append(dict(omission=list(om),orbit_size=count,**finding))
 answer[str(28-k)]=rows

def bound(M,D):
 return (4*M-D-72-F((M-9)*2*M,325))/(M-14)
answer["trace20"]=[[M,str(bound(M,10)),str(bound(M,2))] for M in (35,39)]
assert json.loads((Path(__file__).resolve().parents[1]/"certificate.json").read_text())==answer
print("PASS:",answer)
