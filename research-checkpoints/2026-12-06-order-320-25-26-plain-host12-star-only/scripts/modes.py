from fractions import Fraction as F
for r in range(13):
    assert ((r-F(r*r,13)<=3)==(r in {0,1,2,3,4,9,10,11,12}))
assert 4*15-8*3==36 and F(5*10,15)>3
assert 11*5+2*14==83<112 and 13*3+2*14==67<84
assert 12*(84-15*3)==468
assert 45*6+120+77<468 and 45*6+154<468
assert [13*j-81 for j in (6,7,8,9)]==[-3,10,23,36]
assert [13*j-99 for j in (8,9)]==[5,18]
assert 7**2<51<8**2
assert 3+(5*2)//3==6 and 24-3*7==3
assert 10**2>3*(2*17-18)
assert 5*5+7+6==38<39
print('nonstar small bases ruled out; eleven-hit lows excluded in the twelve-star')
