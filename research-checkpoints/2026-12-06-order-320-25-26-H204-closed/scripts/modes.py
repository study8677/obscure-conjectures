from math import ceil, floor
from fractions import Fraction as F

center=F(320,28)
assert center==F(80,7) and floor(center)==11
assert max((13,15))==15 and 14<15
assert 11*15==165<204 and ceil(F(108,15))==8
assert 9+64+246==319
print('center-one axes <= 11; at most 15 highs per axis')
print('204-high spectrum excluded; 108-high spectrum needs 8..11 axes')
