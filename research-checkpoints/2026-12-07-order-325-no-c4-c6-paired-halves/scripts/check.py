from fractions import Fraction as F
from pathlib import Path
import json,sys
from model import P,patterns
root=Path(__file__).resolve().parents[1]
source=root.parent/'2026-12-07-order-325-star-cocktail-farkas-certificates'
if len(sys.argv)==2:
    source=Path(sys.argv[1])
old=json.loads((source/'certificate.json').read_text())
new=json.loads((root/'certificate.json').read_text())
def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

for k in (4,6):
    for d in range(k+1):
        for mark in (0,1):
            x=F(k+1-2*d,4)+F(mark,2)
            assert x not in (0,1)
assert F(5,4)+F(7,4)==3
assert 39-8==31!=27==39-12

remain={','.join(map(str,c)):c for c in P
        if any(c[:4]) and not c[-1] and ','.join(map(str,c)) not in old}
assert len(remain)==43 and len(new)==14 and new.keys()<=remain.keys()
for key,coeff in new.items():
    c=remain[key]
    assert c[4] and c[6]
    Y,rhs,lo,qmax=patterns(c)
    d=len(rhs)
    w=list(map(F,coeff))
    assert len(w)==d+len(lo)+1 and all(x>=0 for x in w[d:])
    for row in Y:
        assert dot(w,(1,*row[1:d],*row[d:],-row[0]))<=0
    margin=dot(w,(*rhs,*lo,-qmax))
    assert margin>0
    print(key,margin)
print('mixed remaining',len(remain)-len(new))
