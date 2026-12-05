from collections import Counter
from math import isqrt
import re,sys
rows=[s.strip() for s in open(sys.argv[1])]
initial={236:6,237:0,238:2,239:0,240:50}
assert set(rows[:5])=={f'order {n} necessary-spectra survivors {m}' for n,m in initial.items()}
assert len(rows)==len(set(rows))
counts=Counter();remain=Counter();rank2=set()
for row in rows[5:]:
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) (integer|quadratic) \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+)',row)
    assert m is not None
    n,d,h=map(int,m.groups()[:3])
    kind=m.group(4)
    a,b,c,u,v,w,H=map(int,m.groups()[4:])
    assert n in initial and 0<d<h<n and 0<H<n and u+v+w==n-1
    counts[n]+=1
    if u==1:
        s,t=(b+c,b*c) if kind=='integer' else (b,c)
        D=a*a-s*a+t
        A,B=(n*(x*x+(1-s)*x+t)-t for x in (d,h))
        assert D>0 and A>=0 and B>=0 and (n-H)*A+H*B==n*D
        assert isqrt(A*B)**2!=A*B
        print(n,d,h,a,A,B,'nonsquare')
    elif n<240:
        assert u==2 and kind=='integer'
        rank2.add((n,d,h,a,b,c,H))
        print(n,d,h,a,b,c,'requires rank-two replay')
    else:
        remain[n]+=1
        print(n,d,h,a,b,c,'retain')
assert all(counts[n]==z for n,z in initial.items())
assert rank2=={(236,55,57,6,48,59,76),(238,46,47,11,34,49,94),(238,74,75,5,68,77,196)}
assert remain==Counter({240:34})
