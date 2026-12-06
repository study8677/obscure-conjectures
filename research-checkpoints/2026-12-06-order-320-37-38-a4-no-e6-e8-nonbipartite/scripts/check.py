from fractions import Fraction as F
assert F(22,28)+F(1,8)==F(51,56)
assert F(51,56)*F(7,6)>1
assert 88-28*3==4 and 16*12<16**2*(F(21,28)+F(1,8))
assert 22*72+18*248-40*168==-672
assert 2*18-22==14 and 40*(20-9)-18*20==80
for t in range(8,13):
    m=F(t*(13-t),2)
    assert (40*F(t,4)-22*F(t,2)-18)==-t-18
    low=-672+14*m+80*t-(t+18)-t*(t-4)
    assert low>0
    print(t,low)
assert F(13,4)>3 and -672+80*13>0
assert 13-7==6 and 10-4+1==7 and 4+2==6
print('no E6, E8, or nonbipartite ordinary base')
