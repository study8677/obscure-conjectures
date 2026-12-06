from fractions import Fraction as F
from math import comb
for j,rs,dist in [(10,(2,8),[3,4,5,6]),(11,(2,),[4,6])]:
    q=j-1
    alpha=F(j,4)+F(7,292)
    assert [d for d in range(q+1) if any(abs(e-alpha+F(d,2))<=3-alpha for e in (0,1))]==dist
    def k(r,d):
        return sum((-1)**i*comb(d,i)*comb(q-d,r-i) for i in range(r+1) if i<=d and r-i<=q-d)
    assert sum(k(r,0) for r in rs)==45
    assert all(sum(k(r,d) for r in rs)==-3 for d in dist)
    assert 45//3+1==16
    print(j,dist,16)
shapes=[(J,p,J+1-p) for J in (13,15)
        for p in range(1,J//2+1) if J+1-p<=9]
assert shapes==[(13,5,9),(13,6,8),(15,7,9)]
print('remaining (host weight, paired axes, local dimension):',shapes)
