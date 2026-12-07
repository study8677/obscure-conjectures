from fractions import Fraction as F
assert 324-172==152
for s in range(36,45):
    upper=s*(44-s)
    assert 0<=upper<=608
    assert 152*s>2*608
    assert s*upper-F(upper**2,152)<8*s*(s-1)
print('Large star components have at most 35 vertices each.')
