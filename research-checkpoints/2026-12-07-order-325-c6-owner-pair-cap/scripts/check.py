from fractions import Fraction as F
from pathlib import Path
import json,sys
from model import P,patterns,params

root=Path(__file__).resolve().parents[1]
if len(sys.argv)==3:
    oldfile,pairfile=map(Path,sys.argv[1:])
else:
    oldfile=root.parent/'2026-12-07-order-325-star-cocktail-farkas-certificates'/'certificate.json'
    pairfile=root.parent/'2026-12-07-order-325-no-c4-c6-paired-halves'/'certificate.json'
first=json.loads(oldfile.read_text())
prior=json.loads(pairfile.read_text())
new=json.loads((root/'certificate.json').read_text())

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

remain={','.join(map(str,c)):c for c in P
        if any(c[:4]) and not c[-1] and ','.join(map(str,c)) not in first
        and ','.join(map(str,c)) not in prior}
assert len(remain)==29 and len(new)==2 and new.keys()<=remain.keys()
for c in remain.values():
    R=F(25,3)-sum(x*y[3] for x,y in zip(c,params,strict=True))
    if F(1)<=R<2:
        assert 1/(2*R)-F(1,4)>0
        d=F(1,4)/R
        square=(F(1,4)-d)*(F(5,4)-d)
        assert square>=0 and square<(F(1,2)-d)**2
        if R<F(6,5):
            assert square<d*d
for t in range(7):
    cap=max(min(4*t-2*a,16+a) for a in range(t+1))
    assert cap==[0,4,8,12,16,17,18][t]

for key,coeff in new.items():
    c=remain[key]
    Y,rhs,lo,qmax=patterns(c)
    d=len(rhs)
    w=list(map(F,coeff))
    assert len(w)==d+len(lo)+1 and all(x>=0 for x in w[d:])
    for row in Y:
        assert dot(w,(1,*row[1:d],*row[d:],-row[0]))<=0
    margin=dot(w,(*rhs,*lo,-qmax))
    assert margin==1
    print(key,margin)
print('mixed remaining',len(remain)-len(new))
