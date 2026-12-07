from fractions import Fraction as F

q = lambda k: k-F(k*k,12)
C = F(325,35)-F(8,3)
for s,qq in [(F(8,3),q(4)),(F(7,3),q(7))]:
    assert (1-s)**2>C*(3-qq)
for k in range(7):
    assert q(k)>=F(11,8)*F(k,3)
assert [F(11,8)*F(2*k,3)-q(k) for k in (1,2,3)]==[0,F(1,6),F(1,2)]
assert 6*2*F(1,6)+4*F(1,2)==4
for m,t in [(35,F(568,315)),(39,F(252,125))]:
    comp=64+F(11,8)*(F(8*m,3)-32)-4
    assert (comp-99-F((m-9)*8*m,3*325))/(m-14)==t
    print(m,comp,t)
