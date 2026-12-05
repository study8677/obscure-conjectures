import math, re, sys
from collections import Counter
with open(sys.argv[1]) as f:
    rows = [r.strip() for r in f]
counts = {227:0, 228:9, 229:0, 230:7}
assert set(rows[:4]) == {f'order {n} necessary-spectra survivors {z}' for n,z in counts.items()}
assert len(rows) == len(set(rows))
classified = Counter()
remaining = Counter()
for row in rows[4:]:
    m = re.fullmatch(r'survivor (\d+) (\d+) (\d+) (integer|quadratic) \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+)', row)
    assert m is not None
    n,d,e = map(int,m.groups()[:3])
    kind = m.group(4)
    a,b,c,u,v,w,h = map(int,m.groups()[4:])
    assert n in counts and 0<d<e<n and 0<h<n and u+v+w==n-1
    classified[n] += 1
    if u != 1:
        remaining[n] += 1
        print(n,d,e,a,b,c,'retain')
        continue
    s,t = (b+c,b*c) if kind=='integer' else (b,c)
    D = a*a-s*a+t
    assert D>0
    A,B = (n*(x*x+(1-s)*x+t)-t for x in (d,e))
    assert A>=0 and B>=0 and (n-h)*A+h*B==n*D
    assert math.isqrt(A*B)**2 != A*B
    print(n,d,e,a,b,c,A,B,'nonsquare')
assert all(classified[n]==v for n,v in counts.items())
assert remaining==Counter({228:5,230:2})
print('Orders 227 and 229 excluded; 5 spectra at 228 and 2 at 230 remain.')
