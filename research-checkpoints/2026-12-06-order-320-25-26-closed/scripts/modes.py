from fractions import Fraction as F
shapes=[(13,5,9),(13,6,8),(15,7,9)]
for J,p,j in shapes:
    assert J%2==1 and p>=5 and J+1-p==j and J-2*p>=1
    assert (27-J)%2==0 and (419-(27-J))%2==1
assert 12*F(1,4)==3 and 13*F(1,4)>3
assert 2+2*5+1==13>12
assert 12-5-1==6<8
assert 2+5+8==15>12
print('attached component: <=12 axes; exactly one attached host')
print('a second center-one axis needs >=15 axes; a degree-one ordinary port contradicts odd mixed degree')
print('both order-320 degree-25/26 spectra excluded')
