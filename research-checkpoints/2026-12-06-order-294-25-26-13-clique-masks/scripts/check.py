from fractions import Fraction as F
eta=lambda r:F(r)-F(r*r,14)
assert all(eta(r)>3 for r in range(5,10))
assert 3-eta(4)==3-eta(10)==F(1,7)<F(1,2)
assert 3-eta(3)==3-eta(11)==F(9,14)<F(2,3)
assert 13*14+11*6<250 and (13*8)//(13-4)==11
assert min(13*2,1+12*2,12*3)>22
print('mask sizes: 1,2,3,11,12,13; sizes 3 and 11 select no other highs')
print('every high needs at least seven massive lows; global massive count seven through ten')
assert 7*12+7*(2+3+6-4)<250-12*8
print('seven massive lows give mixed dot sum 133 < 154; remaining counts eight through ten')
