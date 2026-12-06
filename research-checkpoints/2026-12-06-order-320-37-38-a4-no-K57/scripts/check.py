from fractions import Fraction as F
from math import gcd
assert 88-28*3==4 and 10-4+1==7
assert 5*21+1==106
res=18-F(5*19**2,106)
assert res==F(103,106) and 106*res==103
assert gcd(103,(32-4)*(40-4))==1
assert 5<40-32
assert [x for x in range(1,73) if x%35==0]==[35,70]
assert 72-70<11
print('six-vector determinant 103 forbidden; K5,7 contrast gives eigen-energy 5<8')
print('all pure (5,7) components excluded')
