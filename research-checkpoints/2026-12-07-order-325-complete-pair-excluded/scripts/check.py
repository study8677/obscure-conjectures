from fractions import Fraction as F
from math import comb
assert 21+63==84
assert all(F(k)-F(k*k,16)>3 for k in range(5,10))
assert F(19,16)**2>F(5,16)*F(127,48)
assert F(7,4)-F(1,16)-F(5,16)>1
assert F(3,4)+F(15,16)-F(5,16)>1
for d in (7,9):
    n=21-d
    upper=60+comb(d,2)+n*(5+d)+comb(n,2)
    req=(684+15+d)//2
    assert upper<req
    print(f"{d=} {upper=} {req=}")
