from fractions import Fraction as F
for j in range(15,24):
    if j>=16:
        assert all(3-r+F(r*r,j+1)<0 for r in range(4,j-2))
    assert j-4>10
    cap=max(1,22-j)*(j-3)
    budget=min(435-(j-1)*(j-F(27,2))-(a-1)*F(29,2)-(40-j-a)*F(23,2) for a in range(1,5))
    assert cap<budget
    print('host',j,'budget',budget,'cap',cap)
assert all(s*(18-s)>=32 for s in range(3,17))
assert all(s*(18-s)>=65 for s in range(5,14))
for s,T in [(14,18),(15,17),(16,16)]:
    assert [t for t in range(s,61) if F(s*t,s+t)<=8][-1]==T
assert 2*27<60<4*17 and 60-2*16<32
assert 3*24>60 and 4*15==60 and 4*14==56
assert 14*4+14-4==66 and 15*3+17-3==59 and 15*3+3*(15-3)==81
assert F(16,2)==8 and F(17,2)>8
trace=2*60+260*(2-F(4,32))
cap=12*31+28+20*4
assert trace==F(1215,2) and cap==480 and trace>cap
print('balanced frame trace:',trace,'>',cap)
print('Excluded: order 320, degrees 37/38, roots 8/28/40.')
