from fractions import Fraction as F
from math import comb

for J in (19,20,21):
    sizes=[r for r in range(1,J+1)if F(r)-F(r*r,J+1)<=3 and r-1<=16 and (r==J or r<=14)]
    assert sizes==[1,2,3]
    ok=[]
    for A in range(1,29-J):
      k=28-J-A
      if k%2:continue
      th=comb(J-1,2)+comb(A-1,2)+A-1
      if 452-17*k-2*th<=k*(2+A-1):ok.append(A)
    assert ok=={19:[1],20:[2],21:[1,3]}[J]
    print('Host',J,'potential partner weights',ok)
assert 21*196+21*min(F(42*42,6),F(42*42,4))>6300
print('J=21 frame bound:',21*196+21*min(F(42*42,6),F(42*42,4)))
for m in range(5,14):
    r=3380+27*m+F(m*(75-m)**2,m+5)+260+m+F(m*(51-m),3)
    assert r>6300
x=min(F(m*(75-m)**2,m+5)for m in (3,4))
y=min(F(m*(51-m)**2,m+5)for m in (3,4))
assert 3380+27*3+x+4*y>6300
print('J=20 frame bound with all classes of size 3 or 4:',3380+27*3+x+4*y)
for c in (12,13,14):
 for t in range(-2,13):
  for s in range(-2,13):
   if c==14 and t!=s:continue
   if 14*t*t+14*s*s-2*c*t*s<=11*(196-c*c):
    assert s>=2*t-15
S=2*19*90-15*152+3*8
B=F(S*S,456)+2788+230+F(S+2*152,3)-2*88
assert B>6300
print('J=19 frame bound:',B,'exceeds 6300')
print('No ordinary host of weight 19,20 or 21 survives.')
