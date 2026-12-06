from fractions import Fraction as F
from pathlib import Path
import json,sys

# Exact star projection squared norm, with root dot and two leaf dot choices.
def star(diag,base,neg,k,d,root,plus,minus):
    s=(k-d)*plus+d*minus
    ss=(k-d)*plus**2+d*minus**2
    rho=diag-base;g=rho+base*k
    return F(ss,rho)-F(base*s*s,rho*g)+(F(root)-F(neg*s,g))**2/(diag-F(neg*neg*k,g))
assert [star(23,4,-15,3,t,4,4,-15) for t in range(4)]==[80,F(27,2),80,F(559,2)]
assert 23*(4+F(19,4))<15**2
assert 23*(4+F(19,3)-F(2*19,9))<15**2
assert 39*(1+F(38,6))<18**2
assert 23*(1+F(38,4))<17**2
assert 39*(4+F(19,6))<17**2
assert F(2*17**2,39-18)>23
assert 2*F(2*17**2,39+1)-23>4
assert F(20,7)>2+F(16,19)
assert (4+F(13*6,9))**2>(23-F(13**2,9))*19
assert 2*(F(6**2,9)+F(19,2))-23==4
assert F(4)*(F(57,2))+F(12)*(-F(19,2))==0
assert F(9)*F(10,3) > 0 and F(9)*(F(10,3)-1)<36
# Largest full stars: neighborhood independence by strict mean gaps.
for k in (4,5):
    assert 39*(1+F(38,k)-F(2*19,k*k))<18**2
    for t in range(3 if k==4 else 2,k+1):
        assert star(39,1,-18,k,t,1,1,-18)>39
assert star(39,1,-18,5,0,1,1,-18)==F(22,3)
assert star(39,1,-18,5,1,1,1,-18)==F(79,3)
# Different one-leaf misses: polarized projection dot 101/6.
assert F(101,6)-F(38,3)>1
assert F(16,6)>2+F(12,19) and F(20,7)>2+F(16,19)
assert 6*F(95,3)+30*F(-19,3)==0
assert 5*F(95,3)+20*F(-19,3)-38<0
C=[set()for _ in range(12)]
for a,b in [(0,j)for j in range(1,6)]+[(6,1)]+[(6,j)for j in range(7,11)]:
    C[a].add(b);C[b].add(a)
D=[set(range(12))-{i}-c for i,c in enumerate(C)]
cap=[(9 if j in D[i] else 6)-len(D[i]&D[j])for i in range(12)for j in range(i+1,12)]
assert sum(cap)==83<108 and min(cap)==0
assert 14*15==210<214 and 15*15-12==213<214
# Final structural cut contradiction.
assert F(45*124*176,300)==F(16368,5)
assert 3272-124*26==48
assert all(d*(16-d)>48 for d in (6,8))
assert all(d*(17-d)>48 for d in (7,9))
assert 102*26+22*36==3444>3272
print('RATIONAL_CHECKS passed; if weight 18 excluded, the 42/43 spectrum has no realizing graph.')
