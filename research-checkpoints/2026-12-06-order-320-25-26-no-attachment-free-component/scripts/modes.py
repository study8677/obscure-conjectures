from fractions import Fraction as F
from math import comb
a=[(13,4,11),(13,5,10),(15,2,11),(15,3,10),(15,4,9),(15,5,8)]
assert [419-k-2*(comb(x-1,2)+comb(y-1,2))-14*k for k,x,y in a]==[128,140,104,120,132,140]
for B,cap in [(8,10),(9,8),(10,6)]:
    for f in range(cap+1,257):
        lo=F(B*f,B+1)-3
        assert lo>F(3,2) and lo*(lo-3)>(10-B)*(f-1)
    print(B,cap)
for T in (13,17):
    limit=4 if T==13 else 3
    assert F(T,4)>3 and F((limit+1)*(T-limit-1),T)>3
    assert all(F((d+3)*(T-d),T)>3 for d in range(1,limit+1))
assert (104-15*3+7)//8==8 and 6+(66+3)//4==23
assert 9+3==12 and 2*(11-4)>12 and 3*(10-2)>12
for d in (2,3):
    assert 23>27-3*d
assert 23>12
for upper,required in ((102,128),(95,104),(102,120),(120,140),(117,120),
                       (133,140),(130,132),(135,140)):
    assert upper<required
print('no attachment-free component; the complete spectra remain open')
