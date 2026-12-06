from fractions import Fraction as F
from math import comb
pms=[(52,84,F(47,2),F(31,2),32,9,F(13,268)),(60,200,F(29),F(21),40,8,F(3,52))]
for c,H,qh,ql,lam,t0,delta in pms:
    for j,ds in [(8,[1,2,3,4,5,6]),(9,[2,3,4,5,6]),(10,[3,4,5,6]),(11,[4,6])]:
        a=F(j,4)+delta
        assert [d for d in range(1,j) if any(abs(e-a+F(d,2))<=3-a for e in (0,1))]==ds
        if j==8:
            assert [e for e in (0,1) if abs(e-a+F(1,2))<=3-a]==[1]
            assert [e for e in (0,1) if abs(e-a+F(5,2))<=3-a]==[0]
    assert F(12,4)+delta>3
    d=12+F(c-12,4)*F(c,320)
    assert F(c,2)*12>d*12+4*lam
    const=qh*H+ql*(320-H)-4*lam*c
    assert 2*ql-qh>0
    for t in range(t0,12):
        phi=sum(min(0,c*F(t,4)-(c-ql)*(F(t,2)-r)-ql)*comb(t,r) for r in range(t+1))
        diff=const+(c*(F(c,2)-d)-ql*F(c,2))*t+phi
        assert diff>0
        print(c,t,diff)
assert 2*(52-32)==2*(60-40)==40
assert F(384,11)<40 and 2*40+6*(40-36)<28*40-896
print('both rows: only attachment-free bipartite simple line bases remain')
