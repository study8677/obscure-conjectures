from fractions import Fraction as F
from itertools import product
for s in range(68,76):
    v=s+7
    D=F(36,5)-F(7*s,v)
    assert D<F(6,7) and 2*s+5<225 and 6*(v-6)>5*v
    for A,B,m in [(-1,3,4),(-2,3,5),(-1,4,5),(0,3,5)]:
        assert (1-F(7*A+s*B,v))**2>D*(5-m+F((A-B)**2,v))
    assert 9*s-230>4*94
    if s>=69:
        assert (1-F(35,v))**2>D*F(25,v)
V=75;D=F(64,75)
assert (1-F(35,V))**2==D*F(25,V) and (1-F(35,V))/D==F(5,8)
survivors=[]
for A,B,m in product(range(-5,6),range(-5,6),range(6)):
    if abs(A)+abs(B)>m or (m-A-B)%2 or (A+4*B-5)%8: continue
    if (1-F(7*A+68*B,V))**2<=D*(5-m+F((A-B)**2,V)):
        survivors.append((A,B,m))
assert survivors==[(-3,0,3),(-3,2,5),(1,1,2),(1,1,4),(5,0,5)]
print('Smaller side seven: larger side at least 69 is impossible.')
print('At larger side 68, all 230 highs are in the host, k=9, and at least 72 lows have type (5,0,5).')
