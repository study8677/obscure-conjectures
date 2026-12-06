import re,sys
from math import gcd,isqrt
from fractions import Fraction as F
from collections import Counter
initial={241:0,242:48,243:46,244:5,245:9}
rows=[x.strip() for x in open(sys.argv[1])]
assert set(rows[:5])=={f'order {n} necessary-spectra survivors {z}' for n,z in initial.items()}
assert len(rows)==len(set(rows))
counts=Counter();remain=Counter();square=Counter()
for row in rows[5:]:
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) (integer|quadratic) \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+)',row)
    assert m is not None
    n,d,h=map(int,m.groups()[:3]);kind=m.group(4)
    a,b,c,u,v,w,H=map(int,m.groups()[4:])
    assert n in initial and 0<d<h<n and 0<H<n and u+v+w==n-1
    counts[n]+=1
    if u!=1:
        remain[n]+=1
        print(n,d,h,a,b,c,'retain')
        continue
    s,t=(b+c,b*c) if kind=='integer' else (b,c)
    D=a*a-s*a+t
    A,B=(n*(j*j+(1-s)*j+t)-t for j in (d,h))
    assert D>0 and 0<=A<B and (n-H)*A+H*B==n*D
    if isqrt(A*B)**2!=A*B:
        print(n,d,h,A,B,'nonsquare')
        continue
    square[n]+=1
    g=gcd(A,B);lo,hi=isqrt(A//g),isqrt(B//g)
    assert (g*lo*lo,g*hi*hi)==(A,B)
    assert B>t and 2*((H+1)//2)>a
    if H*hi>(n-H)*lo:
        print(n,d,h,A,B,'constant high sign cannot balance')
        continue
    assert lo>0 and ((n-H)*lo-H*hi)%(2*lo)==0
    P=((n-H)*lo-H*hi)//(2*lo)
    M=n-H-P
    neg=[(x,y) for x in range(P+1) for y in range(H+1) if 2*lo*x+(lo+hi)*y==a*lo]
    Hpos=[(x,y) for x in range(P+1) for y in range(M+1) if (hi-lo)*x+(hi+lo)*y==a*hi]
    low_non=F(t-A,n);low_adj=low_non+2*d-s
    if (n,d,h)==(242,19,21):
        assert (a,lo,hi,P,M)==(2,1,3,37,163)
        assert neg==[(1,0)] and low_non==1 and low_adj==0
        # Sum codegrees at all other positive lows. The unique positive
        # neighbor must already use this many edges within its own sign.
        within=(P-1)*low_non-(d-1)
        assert within==18
        assert all(x>=1 for x in range(M+1) for y in range(H+1) if 2*lo*x-(hi-lo)*y==a*lo)
        assert P*(d-within)<M
        print(n,d,h,'negative-low capacity',P*(d-within),M)
    else:
        assert (n,d,h,a,lo,hi,P,M)==(243,23,24,3,1,2,63,141)
        assert neg==[(0,1)] and low_non==1
        assert Hpos and max(x for x,y in Hpos)<P
        print(n,d,h,'one high would meet all positive lows',P)
assert counts==Counter({242:48,243:46,244:5,245:9})
assert square==Counter({242:3,243:3,244:1})
assert remain==Counter({242:7,243:30,245:7})
print('Orders 241 and 244 excluded; other counts:',sorted(remain.items()))
