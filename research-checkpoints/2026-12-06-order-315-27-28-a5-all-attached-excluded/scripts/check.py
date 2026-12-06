from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from collections import Counter
from math import prod
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def sg(t):return 1 if t>0 else -1
B=28
p=5
assert F(B*p-p*p-4*p+3*(B-1),8)-4*p==2
for z in range(-p,p+1,2):
 d=lambda e:F(z*z+4*z+3,8)-e*z
 assert d(int(z>0))==int(abs(z)==5)
 assert d(int(z<0))==d(int(z>0))+abs(z)
H=[(1,*h)for h in product((-1,1),repeat=4)]
populations=set()
for a in product(range(-28,29,4),repeat=4):
 if sum(abs(x)for x in a)>28 or len({x%8 for x in a})!=1:continue
 for b in range(-28,29):
  if abs(b)+sum(abs(x)for x in a)>28:continue
  nums=[28+prod(h[1:])*(b+dot(a,h[1:]))for h in H]
  if any(v%16 or not 0<=v<=48 for v in nums):continue
  m=tuple(v//16 for v in nums)
  assert sum(m)==28 and all(sum(v*x[i]*x[j]for v,x in zip(m,H))==0 for i in range(5)for j in range(i))
  populations.add(m)
def row_options(m):
 by={}
 for i,y in enumerate(H):
  if not m[i]:continue
  d=[dot(y,x)for x in H]
  r=[10*y[j]-sum(k*sg(v)*x[j]for k,v,x in zip(m,d,H))for j in range(5)]
  cand=[k for k,x in enumerate(d)if abs(x)==1 and m[k]]
  out=[ids for ids in combinations_with_replacement(cand,3-m[i])
       if all(m[k]>=ids.count(k)for k in set(ids))
       and all(r[j]==-2*sum(sg(d[k])*H[k][j]for k in ids)for j in range(5))]
  if not out:return None
  by[i]=out
 return by
def symmetric(m,rows):
 active=list(rows)
 opts=[sorted({tuple(sorted(sum(cc,()))) for cc in combinations_with_replacement(rows[i],m[i])}) for i in active]
 def visit(s,C):
  if s==len(active):return True
  i=active[s]
  for opt in opts[s]:
   Q=Counter(opt)
   if any(Q[j]!=C[j][i]for j in C):continue
   if any(Q[j]>m[j]*(3-m[j])for j in Q):continue
   C[i]=Q
   if visit(s+1,C):return True
   del C[i]
  return False
 return visit(0,{})
local=global_=0
for m in populations:
 R=row_options(m)
 if R is not None:
  local+=1
  global_+=symmetric(m,R)
assert (len(populations),local,global_)==(96,16,0)
print('five pairs: 96 antipodal populations; 16 pass row test; 0 pass symmetry')
p=6
assert F(B*p-p*p-6*p+8*(B-1),12)-4*p==2
for z in range(-p,p+1,2):
 d=lambda e:F(z*z+6*z+8,12)-e*z
 assert d(int(z>0))==(F(2,3) if abs(z)in (0,6) else 0)
 if z:assert d(int(z<0))==d(int(z>0))+abs(z)
counts=[]
for a,b,c,d in product(range(28),repeat=4):
 if a+b+c+d==27 and 4*b+16*c+36*d==132 and a+d in (0,3):counts.append((a,b,c,d))
assert sorted(counts)==[(0,25,2,0),(2,24,0,1),(3,21,3,0)]
opposite={a+c for a,b,c,d in counts}
assert opposite=={2,6} and max(opposite)*2<28
print('six pairs: opposite-parity population 2 or 6 per row; contradiction')
print('all opposite-pair marked modes for the 27/28 row are excluded')
