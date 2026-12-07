from fractions import Fraction as F
from math import comb
assert [b for b in range(6,11,2) if not (b>=10 and b>1)]==[6,8]
assert 3*8==24 and 36<37 and F(9,37)<F(1,2)
assert 3-F(9,18)==F(5,2)
assert 4-F(16,18)>3
assert 9*17==153 and 2*comb(9,2)==72
assert 153-72==81 and 153-2*72==9
print("K2,6 or K2,8; large odd bases at most two marks; K9,9 needs 81 lows")
