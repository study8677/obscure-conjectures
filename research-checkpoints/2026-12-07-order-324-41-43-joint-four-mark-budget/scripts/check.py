from fractions import Fraction as F
assert 324-172==152
for v in range(26,86):
    for m in range(5,9):
        assert m*(v-m)>4*v
    for m in range(2,5):
        assert (m+3)*(v-m)>4*v
for m in range(5):
    assert F(26-m,26)>=F(11,13)
assert 5*F(11,13)>4
assert 152*4==608 and 608//8==76
for a in range(1,45):
    for b in range(1,45):
        assert 9*2-(2+(a-1)+(b-1))==18-a-b
print('At most four marks jointly over all large ordinary bipartite bases.')
print('At most 608 total marks; large star components account for at most 76 high vertices.')
