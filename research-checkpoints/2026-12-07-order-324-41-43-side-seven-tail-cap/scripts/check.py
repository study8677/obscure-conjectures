from fractions import Fraction as F
for s in range(70,79):
    v=s+7
    D=F(36,5)-F(7*s,v)
    assert D<F(6,7) and 2*s+5<167
    for A,B in ((-1,3),(4,0)):
        assert (1-F(7*A+s*B,v))**2>D*F((A-B)**2,v)
    assert 9*s-172>3*152
print('For smaller side seven, larger side 70 through 78 is impossible.')
