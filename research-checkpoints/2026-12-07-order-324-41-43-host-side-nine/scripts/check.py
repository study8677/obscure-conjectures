from fractions import Fraction as F
for v in range(26,86):
    bound=4 if v>=30 else 5
    ratio=(2-F(8,v))**2/(2-F(4,v))
    assert ratio>1+F(3,bound+1)
for s in (24,25):
    assert 5*s+45<172
    assert 6*s+12<172
    assert 6*23+4*8<172
    assert s+10>=30
assert (24-9-2)**2>7*6*4
print('Same-side co-mark count at most five for v >= 26, four for v >= 30.')
print('Both size-ten host shapes violate the seven-site rank bound (169 > 168).')
