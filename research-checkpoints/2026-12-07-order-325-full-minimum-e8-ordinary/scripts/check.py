from itertools import combinations,product
from collections import defaultdict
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
def ds(n,k):
 if not k:
  if not n:yield ()
  return
 for a in range(-4,5):
  if a*a<=n:
   for z in ds(n-a*a,k-1):yield (a,)+z
out=defaultdict(list)
for a in range(-4,5):
 b=2-a
 if a*a+b*b>16:continue
 for tail in ds(16-a*a-b*b,6):
  y=(a,b)+tail
  vals=[sum(x*z for x,z in zip(y,r)) for r,t in pairs]
  if not all(x in (-4,0,4,8) for x in vals):continue
  out[tuple(x in (0,8) for x in vals)].append(y)
assert len(pairs)==28 and len(out)==72 and sum(map(len,out.values()))==576
for flags,cs in out.items():
 assert len(cs)==8
 assert all(sum(a*b for a,b in zip(x,y))==0 for x,y in combinations(cs,2))
 G=[pairs[i][not f] for i,f in enumerate(flags)]
 assert tuple(map(sum,zip(*G)))==tuple(14*x for x in P)
 assert all(sum(0 != sum(a*b for a,b in zip(r,y)) for y in cs)==2 for r in G)
print(f"paired_roots={len(pairs)} orientations={len(out)} orthogonal_caps_per_orientation=8")
assert 7*21+7<356-168-28
assert 8>4
assert 105+6*15+8*6+105<353
print("degree_36_37: C_low_excluded=True B_triangle_cap=348 required_at_least=353")
