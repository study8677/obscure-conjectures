from fractions import Fraction as F
assert 37*F(76,3)-20*(21-F(29,3))-20*F(70,3)-40==204
D=lambda r:66-22*r+r*r
assert [r for r in range(22) if D(r)>=0]==[0,1,2,3,19,20,21]
def entries(r,t):
 return {(o,e,22*e-22*o+r*t) for e in (0,1) for o in range(max(0,r+t-21),min(r,t)+1) if (22*e-22*o+r*t)**2<=D(r)*D(t)}
assert entries(19,19)=={(17,1,9)}
assert entries(19,20)=={(18,1,6)}
assert entries(19,21)=={(19,1,3),(19,0,-19)}
for r in (2,3):assert all(o==r for o,e,v in entries(19,r))
assert {v for o,e,v in entries(19,1) if not o}=={19}
assert 324>26*(4+F(22,3))
assert 441==45*(1+F(44,5))
assert F(8,3)>2+F(14,22)
assert 400>45*(4+F(22,5))
assert 72**2>45*80
assert 11*18<204
