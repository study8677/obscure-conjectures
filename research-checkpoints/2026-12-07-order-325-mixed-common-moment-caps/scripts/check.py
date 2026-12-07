from fractions import Fraction as F
from pathlib import Path
import json,sys
from model import P,patterns

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

root=Path(__file__).resolve().parents[1]
names=[
 '2026-12-07-order-325-star-cocktail-farkas-certificates',
 '2026-12-07-order-325-no-c4-c6-paired-halves',
 '2026-12-07-order-325-c6-owner-pair-cap',
]
files=list(map(Path,sys.argv[1:])) or [root.parent/n/'certificate.json' for n in names]
assert len(files)==3
prior=[json.loads(p.read_text()) for p in files]
assert [len(p) for p in prior]==[219,14,2]
known=set().union(*(set(p) for p in prior))
remain={','.join(map(str,c)):c for c in P
        if any(c[:4]) and not c[-1] and ','.join(map(str,c)) not in known}
new=json.loads((root/'certificate.json').read_text())
assert len(remain)==27 and len(new)==19 and new.keys()<=remain.keys()
assert sum(bool(rec['directions']) for rec in new.values())==1

for key,rec in new.items():
    c=remain[key]
    extra=rec['directions']
    assert all(len(a)==sum(x>0 for x in c)+1 and any(a)
               and all(type(v) is int for v in a) for a in extra)
    Y,rhs,lo,qmax=patterns(c,extra)
    d=len(rhs); width=d+len(lo)+1
    w=[0]*width
    inds=set()
    for i,x in rec['weights']:
        assert type(i) is int and 0<=i<width and i not in inds and type(x) is int
        inds.add(i)
        w[i]=x
    assert all(x>=0 for x in w[d:])
    for y in Y:
        assert dot(w,(1,*y[1:d],*y[d:],-y[0]))<=0
    margin=dot(w,(*rhs,*lo,-qmax))
    assert margin>0
    print(key,'types',len(Y),'extra directions',len(extra),'margin',margin)
print('mixed remaining',len(remain)-len(new))
