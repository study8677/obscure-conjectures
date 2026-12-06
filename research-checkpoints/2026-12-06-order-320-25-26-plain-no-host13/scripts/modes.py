from fractions import Fraction as F
from math import comb

assert F(15,4)>3 and F(4*13,17)>3 and F(5*10,15)>3
for T in (15,17):
    for d in range(1,5 if T==15 else 4):
        assert F((d+3)*(T-d),T)>3
assert 2*(13-4)>12 and 2*8>13
def need(k,A,B):
    remaining=(419-k)//2-comb(A-1,2)-comb(B-1,2)
    return max(remaining-comb(k,2),2*remaining-14*k)
assert need(13,2,13)==92
assert 12*3+14==50<92 and 11*4+2*14==72<92
print('weight 13: required 92; upper 50 (at least 17 axes), 72 (K2,13)')
for k,A in ((11,5),(13,3),(15,1)):
    bound=(k-3)*(A+1)+42
    assert bound<need(k,A,12)
    print('weight 12, at most one leaf:',k,A,bound,need(k,A,12))
