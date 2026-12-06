from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt
n,a,b,c,h,H=320,8,40,52,50,84
d=F(b*c,n)
p=h*h+h-(b+c)*h+b*c-d
S=max(i for i in range(n+1) if (i-d)**2<=p*p)
hh=S+2*h-b-c
assert 2*23<H<6*15 and hh==38
for w in range(15,24,2):
    for i in range(4,w-2):
        square=i-F(i*i,w+1)
        assert square>=3
        if square==3:
            assert F(i,w+1)!=1 and F(w,w+1)<F(n,c)
assert 3-F(9,16)+1-F(1,16)>3
assert 2*(2-F(4,16))>3
assert (2-F(4,16))+2*(1-F(1,16))>3
assert 4*(1-F(1,16))>3
profiles=[W for W in combinations_with_replacement(range(15,24,2),4) if sum(W)==H]
assert len(profiles)==5
for W in profiles:
    L=sum(w*(c-1-w)-F(w*(w-1)*(hh-w+2),w-3) for w in W)
    U=3*(n-H)
    assert L>U
    print(f'{W}: weighted required at least {L} > {U}')
print('order 320, degree 49/50, roots 8,40,52: spectrum excluded')
