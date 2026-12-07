"""Replay all star projection and trace inequalities exactly."""
from fractions import Fraction as F
from math import comb
C=F(25,3)
C5=C-F(7,4)-4*F(13,14)-F(11,12)
C7=C-F(7,4)-7*F(7,8)
assert C5==F(41,21) and C7==F(11,24)
assert F(9,8)**2>F(3,8)*C5 and F(3,4)**2>F(3,8)*C7
for s in (11,13):
    assert (F(3,4)+F(1,s+1))**2 > (F(5,4)-F(s,s+1))*C5
base=(F(525,4)-9*7-30*F(7,4)/C)/25
assert base==F(1239,500)
stars={}
H=37
for s in (7,9,11,13):
    trace=2*s+F(s*s*(H-s+1)-2*(H-s-7)*comb(s,2),s+1)
    stars[s]=(trace-9*s-30*F(s,s+1)/C)/25
assert list(stars.values())==[F(679,1000),F(873,1250),F(1067,1500),F(1261,1750)]
for tag,v in [('five',base+stars[11]+4*stars[13]),('seven',base+7*min(stars.values()))]:
    assert v>6
    print(f"{tag} stars: middle_trace_lower={v}>6")
