from fractions import Fraction as F
assert 37*F(76,3)-21*(22-F(29,3))-18*F(70,3)-36-1-(1+18-F(23,3))==210
D=lambda r:69-23*r+r*r
assert [r for r in range(23) if D(r)>=0]==[0,1,2,3,20,21,22]
def entries(r,t):
 return {(o,e,23*e-23*o+r*t) for e in (0,1) for o in range(max(0,r+t-22),min(r,t)+1) if (23*e-23*o+r*t)**2<=D(r)*D(t)}
assert entries(20,20)=={(18,1,9)}
assert entries(20,21)=={(19,1,6)}
assert entries(20,22)=={(20,1,3),(20,0,-20)}
for r in (2,3):assert all(o==r for o,e,v in entries(20,r))
assert {v for o,e,v in entries(20,1) if not o}=={20}
assert F(800,9)-47>1
assert (F(-22)+F(20,3))**2>F(23,9)*46
assert 361>27*(4+F(23,3))
assert 484>47*(1+F(46,5))
assert F(8,3)>2+F(13,23)
assert 11*19<210
