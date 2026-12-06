from fractions import Fraction as F
for t in range(8,12):
    assert 13-t>=2 and F(t,4)+2>3
    assert (8+F(40,4)/F(20,3))*t==F(19,2)*t
    assert -720+20+120*t-24>0
    s=F(t,2)
    assert 24*(s-1)-48*(s-F(t,4))==-24
assert 2+1/(F(20,3)-2)>2
assert 60*28+260*24-180*48==-720
assert 24*24-48*F(29,2)==-120
print('all eight-through-eleven-axis nonbipartite bases violate the exterior projector budget')
