"""Exact orbit and low-projection replay for minimum-cost E8 with 19 highs."""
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
def scan19(J,fl):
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
 assert len(edges)==19
 return {"rank":8,"ordinary_sites":8}


from pathlib import Path
import ast
import sys
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'certificates/orbits.txt'
lines=path.read_text().splitlines()
assert lines[0]=='9 4595220'
profiles=set()
ranks=Counter()
total=0
for line in lines[1:]:
    om,tail=line.split(') ',1)
    J=ast.literal_eval(om+')')
    count,pair=tail.split(' ',1)
    mask,fl=ast.literal_eval(pair)
    assert len(J)==9 and J not in profiles
    profiles.add(J)
    selected=[i for i in range(28) if i not in J]
    assert mask==sum(1<<i for i in selected)
    degrees=[((A[i]^fl^(mask if fl>>i&1 else 0))&mask&~(1<<i)).bit_count() for i in selected]
    assert min(degrees)>=6 and all(d%2==0 for d in degrees)
    rankcert=scan19(selected,fl)
    ranks[rankcert['rank']]+=1
    total+=int(count)
    print(J,count,rankcert)
assert (len(profiles),total,dict(ranks))==(22,4595220,{7:7,8:15})
