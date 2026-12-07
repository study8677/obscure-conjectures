from fractions import Fraction as F
assert 220<225 and F(8,21)**2>F(2,21)
assert 5-(13-F(169,21))==F(1,21)
assert 5-(14-F(196,21))==F(1,3)
for adj in (0,1):
    assert [c for c in range(15) if abs(F(c)-F(28,3)-adj)<=F(1,3)] == [9+adj]
assert 2*206>345+6*11
assert 14*3//7==6 and 220//16==13
assert 14*13 == 182 < 17*12 == 204
print("dense count 14 only; >=12 per private high; total upper 182 < 204")
