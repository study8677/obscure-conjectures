from fractions import Fraction as F
from math import comb
assert 5-(13-F(169,21))==F(1,21)
assert 5-(14-F(196,21))==F(7,21)
assert F(7,21)**2>F(7,441)
assert 14*3//10==4 and 180//16==11
assert 11*14<20*12
assert 345+5*13<2*206
assert (280+12)//13==22
assert 8*(36-8-9)-comb(8,2)-comb(9,2)==88
assert 88+4*22==176>172
print("22 exclusive lows per star; K8,9 needs 88; four stars would need 176 total")
