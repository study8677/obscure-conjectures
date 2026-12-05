import re, sys
from math import isqrt
from collections import Counter
from fractions import Fraction as F
with open(sys.argv[1]) as f:
    rows=[l.strip() for l in f]
initial={231:4,232:4,233:0,234:16,235:0}
assert set(rows[:5])=={f'order {n} necessary-spectra survivors {m}' for n,m in initial.items()}
assert len(rows)==len(set(rows))
counts=Counter()
remaining=Counter()
for row in rows[5:]:
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) (integer|quadratic) \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+)',row)
    assert m is not None
    n,d,e=map(int,m.groups()[:3])
    kind=m.group(4)
    a,b,c,u,v,w,H=map(int,m.groups()[4:])
    counts[n]+=1
    assert n in initial and 0<d<e<n and 0<H<n and u+v+w==n-1
    if u!=1:
        remaining[n]+=1
        print(n,d,e,a,b,c,'retain')
        continue
    s,t=(b+c,b*c) if kind=='integer' else (b,c)
    D=a*a-s*a+t
    A,B=(n*(x*x+(1-s)*x+t)-t for x in (d,e))
    assert D>0 and A>=0 and B>=0 and (n-H)*A+H*B==n*D
    if isqrt(A*B)**2!=A*B:
        print(n,d,e,A,B,'nonsquare')
        continue
    assert (n,d,e,a,s,t,u,H,A,B)==(234,30,33,2,62,936,1,58,468,1872)
    # Use v = sqrt(A/n) times an integer vector of amplitudes (-1,1,2).
    assert B==4*A and t<B and (H+1)//2*4>2*2
    P=(n-H-2*H)//2; M=n-H-P
    assert (P,M)==(30,146)
    # A negative low must have exactly one positive-low neighbor and no high.
    assert [(p,h) for p in range(P+1) for h in range(H+1) if 2*p+3*h==a]==[(1,0)]
    # For a mixed-sign low-low pair, edge vs nonedge common-neighbor counts.
    const=F(t-A,n)
    assert const==2 and const+2*d-s==0
    # Each negative low's other d-1 neighbors are negative lows.
    # Summing its codegrees over the P-1 nonadjacent positive lows forces
    # its unique positive neighbor to meet all P-1 other positive lows.
    assert (P-1)*const-(d-1)==P-1
    # Every positive low has some negative neighbor by its eigenvector equation.
    assert all(p>0 for p in range(M+1) for h in range(H+1) if 2*p-h==a)
    assert P*(d-(P-1))<M
    print(n,d,e,A,B,'signed codegree contradiction',P,M)
assert all(counts[n]==z for n,z in initial.items())
assert remaining==Counter({231:2,232:2,234:3})
print('Orders 233 and 235 excluded; remaining spectra:',sorted(remaining.items()))
