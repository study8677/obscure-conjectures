"""Check the exact rank-one obstruction for all 17 roster rows."""
import re, sys
from math import isqrt
with open(sys.argv[1]) as f:
    rows=[line.strip() for line in f]
assert rows[0]=='order 226 necessary-spectra survivors 17'
assert len(rows)==18 and len(set(rows[1:]))==17
for row in rows[1:]:
    m=re.fullmatch(r'survivor 226 (\d+) (\d+) quadratic \(2, (\d+), (\d+)\) \(1, 112, 112\) (\d+)',row)
    assert m is not None, row
    d,e,s,t,h=map(int,m.groups())
    assert 0<d<e<226 and 0<h<226
    D=4-2*s+t
    assert D>0
    A,B=(226*(v*v+(1-s)*v+t)-t for v in (d,e))
    assert 0<=A<B and (226-h)*A+h*B==226*D
    if isqrt(A*B)**2!=A*B:
        print(d,e,A,B,'nonsquare cross product')
        continue
    assert B>t and h>=3
    # Opposite high signs are impossible by forced adjacency and eigenvalue 2.
    # If high signs are constant, either balancing fails, or the two possible
    # edge drops to low-degree sites cannot sum to the required eigenvalue.
    if h*h*B>(226-h)**2*A:
        print(d,e,A,B,'constant high sign cannot balance')
    else:
        assert A%226==B%226==0
        a,b=isqrt(A//226),isqrt(B//226)
        assert 226*a*a==A and 226*b*b==B
        pos_num=(226-h)*a-h*b
        assert a>0 and 0<=pos_num and pos_num%(2*a)==0
        pos=pos_num//(2*a)
        patterns=[(x,y) for x in range(pos+1) for y in range(226-h-pos+1)
                  if (b-a)*x+(b+a)*y==2*b]
        assert patterns and h*min(x for x,y in patterns)>d*pos
        print(d,e,A,B,'positive-low cut capacity',pos,patterns)
print('Order 226: all 17 necessary spectra excluded.')
