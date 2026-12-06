from math import ceil
assert [13*j-90 for j in (7,8,9)]==[1,14,27]
assert 5**2<27<6**2 and 13-14==-1
assert 18**2>3*56 and 13**2>3*52
assert 20**2>27*10 and 17**2>27*3
assert 3*(9*27-100) + (-27-90) -9*(10+81)==-507
assert 3*5-(5//2)>12
assert 45*2+60*6<468 and 45*5+60*4<468 and 45*8<468
assert 45*3+60*2+192<468 and 45*4+192<468
assert 60*6+96<468 and 45*4+60*3+96<468
assert 45*2+60*4+96<468
for N in (5,6):
    M=ceil((468-96-45*N)/60)
    assert 2*M>12-ceil(3*N/2)
print('all three full-low counts excluded for the weight-twelve star')
print('weight twelve excluded in all attachment-free components')
