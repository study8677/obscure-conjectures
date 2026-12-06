from math import isqrt
for e in range(2,19):
    cap=min(22,isqrt(36*(1+e)))
    need=70*(1+e); available=2*(8+e)*cap
    assert need>available
    print(e,need,available)
# e=1: at least one extremal mismatch of size 8 in each direction.
assert 70*2 > 9*(7+8)
# P projection onto the difference costs 8^2/(2*2)=16
# and projection onto the sum costs (2*a-8)^2/(2*(22+20)).
assert (2*11-8)**2 > (18-16)*(2*(22+20))
for w in (11,13,15,17,19,21,23):
    extra=w+2*w-29
    assert extra<=w+17
    h=2*w-38
    # e=1 uses one unit per opposite-class member, and leaves
    # mixed slack >=9 on each of the two endpoints.
    if w<=17: assert h<0
    print('star size',w,'requires t_i <= s_i +',h,'on any unit-edge class')
# e=0: if signed difference d>=3 and a+d>=22, the least
# possible hit product is a=22-d, which already violates 18.
for d in range(3,7):
    assert 43*d*d+(44-3*d)**2>18*86
# For any two distinct classes their combined remaining budget
# is at most w+2*(2*w-29), before subtracting any excess costs.
for w in (15,17,19):
    lhs=32+w+2*(2*w-29)
    assert lhs<70
    print('star size',w,'zero-excess pair bound',lhs,'< 70')
from itertools import combinations_with_replacement
from pathlib import Path
import json
from model import node
def dot(a,b):return sum(x*y for x,y in zip(a,b))
p=Path(__file__).resolve().parents[1]/'certificates'/'weights.json'
data=json.loads(p.read_text())
assert set(data)=={'15','17','19'}
for w in (15,17,19):
    z=data[str(w)]
    assert len(z)==5 and all(type(x) is int for x in z) and min(z[3:])>=0
    m,U,e=node(w,w,0)
    gap=sum(c*min(0,dot(x,z)) for (_,_,c),x in zip(m,U))-dot(e,z)
    assert gap>0
    print('single-class star size',w,'types',len(m),'exact margin',gap)
assert not any(sum(p)==72 for p in combinations_with_replacement((21,23),4))
print('degree-37/38 spectrum excluded')
