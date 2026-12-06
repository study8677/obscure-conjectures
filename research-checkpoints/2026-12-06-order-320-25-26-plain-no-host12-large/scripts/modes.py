from fractions import Fraction as F
from math import comb
rres=lambda r:13*(3-r)+r*r
assert [rres(r) for r in (10,11,12)]==[9,17,27]
assert 13-(11*13-11**2)==-9 and -(10*13-11**2)==-9
assert [j*13-100 for j in (8,9,10)]==[4,17,30]
assert 13-17==-4 and 13-4==9 and 30-9>13
assert [j*13-110 for j in (9,10)]==[7,20]
assert 20**2>9*17 and 13-20==-7
assert 2*(17-9)==16 and 14**2>9*16
assert 2*(9-4)==10 and 14**2>17*10
assert 3*(9-2*4)==3 and 17**2>27*3
assert 10+2>11 and 11-10+1==2
required=2*(202-comb(11,2))-14*15-15*2
assert required==54
assert max(8+5*7,16,6*7,6*7+9,4*7+2*9)<required
print('eleven-hit lows excluded; weight 12 excluded in attachment-free bases with at least 17 axes')
