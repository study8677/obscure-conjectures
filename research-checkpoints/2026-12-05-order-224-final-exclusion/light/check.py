from math import comb
from fractions import Fraction as F
H=60
for u,v in ((7,7),(6,8),(8,8)):
 k=28-u-v
 e=comb(u-1,2)+comb(v-1,2)+min(u-1,v-1)
 c=422-15*k-2*e
 assert c>=10*k
 print((u,v),'mixed-degree',k,'minimum c per incidence',F(c,k))
assert [n for n in range(8,18,2) if 7*n//2<=H]==[8,10,12,14,16]
for part in (7,8):
 print('odd bipartite',part,'highs',7*part,'outside',H-7*part)
 assert 0<H-7*part<13
for b in (10,12):
 M=7*b//2
 for r in range(1,b-6):
  m=M-7*r
  if not 0<m<=24:continue
  upper=42*b-133*r+7*r*r
  assert upper<10*m
  print('odd half-integral',b,r,m,upper)
# At b=8 and r=1, two half selectors have at least C(6,2) common highs.
assert comb(6,2)>12
print('b=8: a sole half-selector cannot cover the cut')
for a,b in ((7,6),(8,5),(8,6)):
 lower=b*(8+a-10)
 assert lower>25
 print('even bipartite selected star sizes',a,b,'forced edges at least',lower)
assert 2*(204-comb(5,2)-comb(7,2))-14*14>10*14
assert 8*8>H
cases=0;gap=None
for b in range(9,13):
 for n8 in range(6,b+1):
  n6=b-n8
  M=3*n6+4*n8
  for r6 in range(n6+1):
   for r8 in range(n8+1):
    r=r6+r8;T=6*r6+8*r8;m=M-T
    if not (0<m<=24 and r):continue
    if r6 and n8-r8<6:continue
    if r8 and b-r<8:continue
    assert 2<=r<=6
    lower=(8-r)*6*r6+(6-r)*8*r8
    assert lower>2*m
    cases+=1;gap=lower-2*m if gap is None else min(gap,lower-2*m)
print('even half-integral degree cases',cases,'strict cut gap at least',gap)
