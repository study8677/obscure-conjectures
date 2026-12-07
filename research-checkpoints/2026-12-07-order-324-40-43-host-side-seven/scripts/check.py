from fractions import Fraction as F
from math import ceil
from itertools import product
rows=[]
for s in range(27,73):
    t=8;v=s+t;D=F(36,5)-F(s*t,v)
    for p in range(1,7):
        def cap(a,b):
            return max(k*min(b,36)+(a-k)*min(b,8 if k==p else 9) for k in range(min(a,p)+1))
        U=min(cap(t,s),cap(s,t),230)
        for N in range(max(v-1,ceil(230-45*D)),U+1):
            j=230-N
            if max(F(j,9 if p==6 else 45),F(1,2) if j else 0)<=D:
                rows.append((s,p,N))
assert len(rows)==76 and min(s for s,p,N in rows)==35
for s,p,N in rows:
    v=s+8;D=F(36,5)-F(8*s,v)
    assert N>2*s+6
    assert 6*(v-6)>5*v
    assert all((m+3)*(v-m)>5*v for m in range(3,6))
    assert 8*(v-2)>5*v
    for A,B,m in [(-1,3,4),(-1,4,5),(-2,3,5),(0,3,5)]:
        assert (1-F(8*A+s*B,v))**2>D*(5-m+F((A-B)**2,v))
    if s<=53:
        assert (1-F(5,v))*(9*s+288-2*N)>192-2*N+9*v-5*D
    elif s<=56:
        for A,B in product(range(-5,6),repeat=2):
            if abs(A)+abs(B)==abs(A-B)==5:
                assert (1-F(8*A+s*B,v))**2>D*F(25,v)
        assert (1-F(4,v))*(9*s+288-2*N)>192-2*N+9*v-5*D
    else:
        for A,B,m in [(4,0,4),(4,1,5),(4,-1,5),(5,0,5)]:
            assert (1-F(8*A+s*B,v))**2>D*(5-m+F((A-B)**2,v))
        assert 9*s-N>3*94
print('76 coarse size-eight profiles, all excluded by trace or low-dot bounds.')
