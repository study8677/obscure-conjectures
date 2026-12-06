from fractions import Fraction as F
from math import ceil
mu=F(2,21);D=2-F(12,16)-mu
for r in (1,2):
 C=[p for p in range(-2,13) if F(r)-F(r*r,5)+(r-5*(F(p,16)+mu))**2/(5*(1+5*F(13,84)))<=D]
 if r==1:assert max(C)==7
 else:assert not C
assert 4*12+6*7+18*9==252<276
assert F(71,84)*F(7,4)>1 and F(71,84)*3>1
N=315;H=119
assert [a for a in range(H//9+1)if (H-9*a)%7==0]==[0,7]
M=ceil(F(180**2,1044))
assert M==32 and 18*12**2+M*9**2>400*12
assert 7*M>196
assert 2*H//7==34 and 2*H%7==0
# Losses in the final frame trace, with total axis count 34 and bipartite size >=14.
loss=max(F(5,4)*34,23+F(5,4)*(34-14),2*23)
assert loss==48
target=F(11,2)*34-loss
assert target==139>16*7
print('all 119 highs must come from 7-regular bases, on 34 axes')
print(f'16 times frame-projection trace at least {target}, exceeds {16*7}')
print('order-315 degree-27/28 spectral row excluded')
