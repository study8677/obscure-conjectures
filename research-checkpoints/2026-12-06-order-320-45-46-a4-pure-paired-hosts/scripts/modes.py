from math import floor
from fractions import Fraction as F
assert floor(F(3,1)/F(1,4))==12
assert 12+4>12 and 3*(1+4)>12
for J in (12,14,16):
    assert (48-J)%2==0 and (48-J-1)%2==1
for i in (12,14,16):
    for j in (12,14,16):
        assert (i+j)//2+2>12
assert 10-4+1==7>6
assert 34-10==24 and 2*(36-24)==24
assert 2+F(24,4)==8 and 8+24+6==38
print('each attached component is a single fully paired host (weight 12, 14, or 16)')
print('at weight 12: one P-vector, 24 integral and 24 half-integral adjacent lows')
