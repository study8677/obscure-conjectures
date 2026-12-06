from fractions import Fraction as F
from math import comb
cost=lambda r:F(r)-F(r*r,13)
assert (cost(10),cost(11))==(F(30,13),F(22,13))
assert 2*cost(10)-3==F(21,13)>1
assert 10-F(10*11,13)==F(20,13)
assert 20**2>9*17
assert 12-11+2==3 and 12-12+2==2 and 12-10+2==4
T=202; E=comb(11,2); k=15
required=max(T-E-comb(k,2),2*(T-E)-14*k)
assert required==84
assert 11*2+4*11==66<required
assert 9*2+6*10==78<required
print('minimum required:',required,'upper bounds: 66 and 78')
print('weight 12 needs at least four leaves (attachment-free base, at least 17 axes)')
