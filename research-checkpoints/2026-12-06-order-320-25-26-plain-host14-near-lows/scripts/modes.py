from math import comb
from fractions import Fraction as F
rvals=[r for r in range(15) if (r<12 or r==14) and r-F(r*r,15)<=3]
assert rvals==[0,1,2,3,4,11,14]
expected={0:[(0,0)],1:[(1,0)],2:[],3:[(2,0),(3,1)],4:[(3,0),(4,1)],
          11:[(8,0),(9,1)],14:[(11,1)]}
for r in rvals:
    room=3-r+F(r*r,15)
    opts=[(j,e) for j in range(max(0,r+11-14),min(r,11)+1) for e in (0,1)
          if (e-j+F(11*r,15))**2<=room/15]
    assert opts==expected[r]
    print(r,opts)
assert F(2,15)<1 and F(44,15)+F(1,15)==3
assert 203-comb(13,2)==125 and 2*125-14*13==68
assert 13*3+4*7<68<=13*3+5*7
assert 13+12*3+2*7<68<=13+12*3+3*7
assert 5*14>5*11 and 6*3>14 and 3*14>3*11
assert (6*comb(14,2))//55==9 and (6*comb(14,2)-91)//55==8
print('near low counts: 7..9 without a full low; 4..8 with one')
