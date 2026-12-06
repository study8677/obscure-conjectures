from fractions import Fraction as F
from math import comb
for j,rs,dist in [(10,(2,8),[3,4,5,6]),(11,(2,),[4,6])]:
    q=j-1;c=F(j,4)+F(3,68)
    assert [x for x in range(q+1) if any(abs(e-c+F(x,2))<=3-c for e in (0,1))]==dist
    def k(r,x):
        return sum((-1)**i*comb(x,i)*comb(q-x,r-i) for i in range(r+1) if i<=x and r-i<=q-x)
    assert sum(k(r,0) for r in rs)==45
    assert all(sum(k(r,x) for r in rs)==-3 for x in dist)
assert F(7,4)+2>3 and F(12,4)+F(3,68)>3
shapes=[(J,p,J+1-p) for J in range(12,37,2) for p in range(1,J//2+1) if J+1-p<=9]
assert shapes==[(12,4,9),(12,5,8),(12,6,7),(14,6,9),(14,7,8),(16,8,9)]
assert all(2*((48-J)-(36-J))==24 for J,_,_ in shapes)
assert 24*13>F(19,2)*13+36*5
assert 112-36*3==4 and 10-4+1==7 and 4+2==6
print('allowed attached (weight, pairs, local axes):',shapes)
print('nonbipartite simple bases: only K8 or 9..12 axes remain')
