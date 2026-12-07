"""Exact orbit and low-projection replay for minimum-cost E8 with 17 or 18 highs."""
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
def scan18(om):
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
 assert len(by_mask) in (8,44,72)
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
  assert len(edges)==18

 return {"deficit_masks":len(by_mask), "raw_deficits":sum(raw.values())}

def scan17(J,fl):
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
 assert len(edges)==17
 return {"rank":8,"ordinary_sites":8}


from pathlib import Path
from sys import argv
root=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1]/'certificates'
for m,n,total in ((18,6,206976),(17,33,9307872)):
    lines=(root/f'orbits{m}.txt').read_text().splitlines()
    assert lines[0]==f'{28-m} {total}'
    certs=[]
    sizes=[]
    for line in lines[1:]:
        O,sz,mask,flip=map(int,line.split())
        assert O^mask==(1<<28)-1 and not O&mask
        assert O.bit_count()==28-m and mask.bit_count()==m
        om=tuple(i for i in range(28) if O>>i&1)
        J=[i for i in range(28) if mask>>i&1]
        info=scan18(om) if m==18 else scan17(J,flip)
        certs.append(info)
        sizes.append(sz)
        print(m,O,sz,info,flush=True)
    assert len(certs)==n and sum(sizes)==total
    if m==18:
        assert [x['raw_deficits'] for x in certs]==[977,1009,1009,1063,1009,1009]
        assert [x['deficit_masks'] for x in certs]==[8,44,44,72,72,72]
    else:
        assert Counter(x["rank"] for x in certs)=={7:17,8:16}
        print('rank counts',Counter(x['rank'] for x in certs))
for M in (35,39):
    def bound(D):return (4*M-D-72-F((M-9)*2*M,325))/(M-14)
    assert (bound(10),bound(2))=={35:(F(262,105),F(302,105)),39:(F(334,125),F(374,125))}[M]
    print(M,bound(10),bound(2),flush=True)
