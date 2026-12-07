from fractions import Fraction as F
from math import comb
from itertools import product

assert (5*4+78*36+240*45-324*41)//2==172
assert 4*(9-2)==28
assert all(sum((-1)**k*comb(h,k)*comb(14-h,2-k) for k in range(3))==-5 for h in (6,8))
assert 1+F(comb(14,2),5)<28
for r,p in product(range(1,17),range(1,7)):
    m=comb(r,2)-(max(0,r-p)*max(0,r-11)+1)//2
    assert 5*m<=24*r+28*p
for v in range(2,26):
    for a in range(1,v//2+1):
        b=v-a
        for p in range(1,7):
            m=min(a*b,min(p,a)*b+(a-min(p,a))*min(9,b),
                      min(p,b)*a+(b-min(p,b))*min(9,a))
            assert 5*v*m<=96*a*b+28*p*v
assert 28*(24-F(96,5))==24*F(28,5)
assert F(96,5)*F(36,5)+F(28,5)*6==F(4296,25)<172
print('Petal ranks 14–16 with owner-side size one excluded by residual signs and the 14-bit distance bound.')
print('Nonbipartite ranks through 16 and ordinary bipartite base sizes through 25 pass the weighted cost–mode bound.')
print('172 > 4296/25: some ordinary bipartite base has at least 26 sites.')
