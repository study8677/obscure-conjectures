"""Replay the interval, code-packing, and exact count arithmetic."""
from fractions import Fraction as F
from itertools import combinations
assert F(25,16)>F(155,112)
assert 168+4*21+6==(488+28)//2
assert 220+8*4<255
assert all(250+3*(5-h)-6*h<255 for h in (3,5))
assert 250+3*3-6<255
assert 105+114+55-6-3*4==256
# Disjoint triples fix the first six sites. Every extra triple must
# use the last site, one from each block, with no shared pair.
other=[{a,b,6} for a in range(3) for b in range(3,6)]
assert not any(all(len(a&b)<=1 for a,b in combinations(fam,2))
               for fam in combinations(other,4))
assert 6*4>7*3
assert 105+114+15+12+6+4==256 and (488+22)//2==255
print("b=7 forced; h=1 and four A neighbors; six-code incidence gives triangle count 256, required 255")
