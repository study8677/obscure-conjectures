from fractions import Fraction as F
from math import lcm, comb
assert lcm(*range(1,37))==144403552893600
for s in (33,34,35):
    cap=F(36,5)-F(s,s+1)-F(84,25)-F(11,4)
    assert 0<=cap<F(1,2)
    assert cap*F(5,4)<F(3,4)**2
    vmin=min(25,s+1)
    assert F(2*(vmin-2),vmin)>F(5,4)
    assert F(vmin-1,vmin)>F(1,2)
    assert comb(11,2)-(172-s-84)<=2
cap=F(36,5)-F(35,36)-F(66,25)-F(14,4)
assert 0<=cap<F(1,2) and cap*F(1,2)<F(1,2)**2
assert 2*(comb(14,2)-71)==40<8+11*3
print('O11: residual dot is below 3/4; O14: missing-edge trace 40 is below 41.')
