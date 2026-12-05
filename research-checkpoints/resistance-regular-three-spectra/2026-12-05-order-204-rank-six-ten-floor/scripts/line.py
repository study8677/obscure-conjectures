from math import comb
pairs=[]
for a in range(1,9):
 b=16-a
 if a>b:continue
 t=comb(a-1,2)+comb(b-1,2)+(a-1)
 if t>=146-8*12:pairs.append((a,b))
assert pairs==[(1,15),(2,14),(3,13),(4,12),(5,11),(6,10)]
assert max(r for r in range(8) if 16*r-r*r<=48)==4
assert [r for r in range(1,15) if 15*r-r*r<=45]==[1,2,3,4,11,12,13,14]
assert max(40+7*t+comb(8-t,2) for t in range(6))==78<79
assert 3*5>14 and 4*4>14 and 4+8<13
assert 8*4+0==32<36
assert max(24+8+28,49+13)<68
assert 2*4+7>14
assert 8*10-(6*3-10)>30
assert 146-(10+36+5)==95==8*12-1
assert all((80-8*b)**2>(100-b*b)*(70-64) for b in range(9))
assert 10-1>30-2*12
print('Exact generalized-line codegree and projection inequalities verified')
from fractions import Fraction
cap=Fraction(24*112*92,204)
assert cap==Fraction(20608,17) and 2*(cap//2)==1212
assert (112*12-1212)//2==66
