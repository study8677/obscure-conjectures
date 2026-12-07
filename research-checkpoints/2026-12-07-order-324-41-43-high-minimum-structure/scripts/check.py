from fractions import Fraction as F
from math import comb
for d in range(13,25):
    a=1+d*(25-d)
    assert F(a*d,a+d)>F(36,5)
for s in range(28,37):
    l=44-s
    assert comb(s-1,2)+3*l+comb(l,2)+(s-4 if s==28 else 0)<639+s
assert min(d*(25-d) for d in range(13,16))>15
assert [(a,b) for a in range(2,16) for b in range(1,16) if 32-2*a-b>=26]==[(2,1),(2,2)]
assert 2*12>13
print("hub degrees 25–27; nonbipartite and petal components excluded")
