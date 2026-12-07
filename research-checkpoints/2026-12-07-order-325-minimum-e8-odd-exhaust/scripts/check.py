"""Exact orbit and low-projection replay for minimum-cost E8 with 9 or 11 highs."""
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
def selected_rank(J,fl):
 V=[pairs[i][fl>>i&1] for i in J]
 return rank(V)
from pathlib import Path
from sys import argv
root=Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1]/'certificates'

for m,n,total in ((9,1,20160),(11,3,272160)):
    lines=(root/f'orbits{m}.txt').read_text().splitlines()
    assert lines[0]==f'{28-m} {total}' and len(lines)==n+1
    sizes=[]
    for l in lines[1:]:
        om,sz,mask,fl=map(int,l.split())
        assert om^mask==(1<<28)-1 and not om&mask and mask.bit_count()==m
        J=[i for i in range(28) if mask>>i&1]
        deg=[((A[i]^fl^(mask if fl>>i&1 else 0))&mask&~(1<<i)).bit_count() for i in J]
        assert min(deg)>=6 and all(d%2==0 for d in deg)
        r=selected_rank(J,fl)
        assert r==7
        sizes.append(sz)
        print(m,om,sz,r)
    assert sum(sizes)==total
