import re,sys
from collections import Counter
from math import gcd,isqrt
expected={316:0,317:0,318:1,319:3,320:64,321:0}
rows=open(sys.argv[1]).read().splitlines()
assert set(rows[:len(expected)])=={f'order {n} necessary-spectra survivors {k}' for n,k in expected.items()}
assert len(rows)==len(set(rows))
seen=Counter(); remaining=Counter()
for row in rows[len(expected):]:
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) (integer|quadratic) \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+)',row)
    assert m
    n,d,h=map(int,m.groups()[:3]); kind=m.group(4)
    a,b,c,u,v,w,H=map(int,m.groups()[4:])
    assert n in expected and 0<d<h<n and 0<H<n and u+v+w==n-1
    seen[n]+=1; why=None
    if u==1:
        s,t=(b+c,b*c) if kind=='integer' else (b,c)
        D=a*a-s*a+t
        A,B=(n*(j*j+(1-s)*j+t)-t for j in (d,h))
        assert D>0 and 0<=A<B and (n-H)*A+H*B==n*D
        if isqrt(A*B)**2!=A*B:
            why=f'nonsquare mixed product {A}*{B}'
        else:
            forced=(t-B)%n != 0 or (B>t and 2*((H+1)//2)>a)
            if forced:
                if A==0:
                    why='nonzero constant-sign highs cannot balance zero lows'
                else:
                    from fractions import Fraction
                    ratio=Fraction(isqrt(A*B),A)
                    diff=H*ratio
                    if diff>n-H or diff.denominator!=1 or (diff.numerator-(n-H))%2:
                        why='constant-sign highs incompatible with integral balanced low signs'
    if why is None: remaining[n]+=1
    print(row + ' : '+(why or 'retain'))
assert all(seen[n]==v for n,v in expected.items())
print('Residual counts:',[(n,remaining[n]) for n in expected])
