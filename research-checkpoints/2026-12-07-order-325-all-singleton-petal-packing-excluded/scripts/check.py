from fractions import Fraction as F
from math import comb

assert F(8*97,125)>6
assert all(F(8,4)+F(k+1,4)>3 for k in range(4,8))
assert 6*12<84==7*12
R=F(325,39)-7
assert R==F(4,3)
paired_center=F(1,4)/R
paired_angular=F(1,4)-paired_center
assert (paired_center,paired_angular)==(F(3,16),F(1,16))
lo,hi=paired_center-paired_angular,paired_center+paired_angular
assert (lo,hi)==(F(1,8),F(1,4))
dist=[d for d in range(7) if any(lo<=g-F(11,4)+F(d,2)<=hi for g in (0,1))]
assert dist==[4,6] and all(6-2*d<=-2 for d in dist)
assert 1+6//2==4
mixed_center=F(1,2)/R
mixed_angular_sq=(1-1/R)*paired_angular
assert mixed_center==F(3,8) and mixed_angular_sq==F(1,8)**2
assert mixed_center-F(1,8)==F(1,4)
assert 39*7-84==189 and 7*28==196
assert 189-F(196,2)-(241-196+comb(7,2))==25>6*4
assert 189-F(196,2)-(241-196)==46>7*4
print(R,lo,hi,dist,"paired needs",25,46,"limits",24,28)
