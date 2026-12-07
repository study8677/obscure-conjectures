"""Exact arithmetic for each rank-nine ordinary-coordinate envelope."""
from fractions import Fraction as F
from math import comb
need=F(9*35,2)
# small negative sets, with a singleton or empty half
assert 72+60+F(21,2)+5+F(10,6)<need
assert 72+63+F(21,2)+5+F(10,6)<F(9*39,2)
assert 72+80+5<need
assert 72+75+5+F(10,6)<need
# K5 with five, or multiple four-negative sets
assert 72+65+14<need
assert 72+70+F(27,2)<need
bounds=[F(21,2)+15+F(3,2)*comb(s,2)+F(1,2)-2*(6+s) for s in range(5)]
assert max(bounds)==15 and 72+70+max(bounds)<need
# K4 plus two satellites
assert max(F(5,2)*b-2*max(b,6) for b in range(10))==F(9,2)
assert 72+70+F(25,2)<need
assert 72+60+F(37,2)<need
assert 72+63+F(37,2)<F(9*39,2)
print("all coordinate envelopes are strictly below the row budgets; cap=24")
