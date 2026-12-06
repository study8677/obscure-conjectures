from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb,isqrt
rosters=[]
for m in range(2,6):
 for ds in combinations_with_replacement(range(14,23,2),m):
    E=sum(ds);t=E//2;n=m+t
    if E>72 or max(ds)>t or (E<72 and 72-E<11):continue
    rosters.append(ds)
    assert t-2*comb(m,2)>=2
    assert all(z-F(z*z,n)>3 for z in range(4,max(m,t+m-14)))
    if m>=4:
        assert all(3+p-F((3-p)**2,n)>3 for p in range(1,t+1))
        assert 3-F(9,n)+(1-F(3*t,n))**2/(8-F(m*t,n))>3
print('feasible degree-size envelopes tested:',len(rosters))
margins=[]
for a,b in combinations_with_replacement(range(14,23,2),2):
 for z in range(6,39-b):
    margin=z*(38-isqrt(18*(28+2*z)))-(3*(a+b)+2*z-112)
    assert margin>0
    margins.append(margin)
print('common-low integer cases:',len(margins),'minimum strict margin:',min(margins))
print('degree-37/38: only odd star high bases remain')
