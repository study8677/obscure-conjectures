from fractions import Fraction as F
from math import comb
assert (5*3+75*36+243*45-324*40)//3==230
for d in (8,10):
    assert ((18-2*d)**2-18)//2==-7
assert 1+F(comb(18,2),7)<28
for r in range(1,21):
    for p in range(1,7):
        assert comb(r,2)-(max(0,r-p)*max(0,r-11)+1)//2<=5*r+14*p
for v in range(2,35):
    for a in range(1,v//2+1):
        b=v-a
        if F(a*b,v)>F(36,5):
            continue
        for p in range(1,7):
            def cap(n,d):
                return max(k*d+(n-k)*min(8 if k==p else 9,d)
                           for k in range(min(n,p)+1))
            assert v*min(230,cap(a,b),cap(b,a))<=20*a*b+14*p*v
for v in range(35,83):
    for m in range(7,11):
        assert m*(v-m)>5*v
assert 7*F(29,35)>5
for s in (34,35):
    assert s*282-F(282**2,94)<8*s*(s-1)
    assert s-20*F(s,s+1)-14<=F(14,9)
assert 20*F(36,5)+14*6+F(14,9)<230
print('An owner-side-one petal has at most 32 high vertices.')
print('At most one base of order >=35 can be a star.')
print('The resulting weighted budget forces a nonstar ordinary bipartite base of order >=35.')
