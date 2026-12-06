from fractions import Fraction as F
from math import gcd, isqrt

S = (32 - 4) * (40 - 4)
def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
for p in (103, 127, 29):
    assert prime(p) and gcd(p, S) == 1
assert 1 + 21 * 6 == 127
assert (1 + 21 * 5) * 18 - 5 * 19**2 == 103
center = F(4 * 19**2, 1 + 21 * 4)
rad = 18 - center
assert rad == F(86, 85)
ts = [t for t in range(-18, 19) if abs(t - center) <= rad]
assert ts == [16,17,18]
D = {t:(1+21*4)*(rad**2-(t-center)**2) for t in ts}
assert D == {16:4,17:87,18:0} and 87 == 3 * 29
assert min(40 - 4, 40 - 32) == 8
print('K6 determinant 127; five-host and low determinant 103')
print('four-host, two-low determinants: 4,87,0; 87 impossible')
print('twin contrast energy 5 below Q frame eigenvalue 8')
