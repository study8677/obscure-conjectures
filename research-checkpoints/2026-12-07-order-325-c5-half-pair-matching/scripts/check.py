from pathlib import Path
import json,sys
from model import P,patterns

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

root=Path(__file__).resolve().parents[1]
past=[
 '2026-12-07-order-325-star-cocktail-farkas-certificates',
 '2026-12-07-order-325-no-c4-c6-paired-halves',
 '2026-12-07-order-325-c6-owner-pair-cap',
 '2026-12-07-order-325-mixed-common-moment-caps',
]
paths=list(map(Path,sys.argv[1:])) or [root.parent/n/'certificate.json' for n in past]
assert len(paths)==4
old=[json.loads(p.read_text()) for p in paths]
assert [len(p) for p in old]==[219,14,2,19]
previous=set().union(*(set(p) for p in old))
remain={','.join(map(str,c)):c for c in P
        if any(c[:4]) and not c[-1] and ','.join(map(str,c)) not in previous}
cuts=json.loads((root/'certificate.json').read_text())
assert len(remain)==8 and cuts.keys()<=remain.keys()
full=[]
for key,branches in cuts.items():
    c=remain[key]; allowed=set(range(c[5]//2+1))
    assert {int(k)for k in branches}<=allowed
    if {int(k)for k in branches}==allowed:
        full.append(key)
    for k,u in branches.items():
        Y,rhs,lo,qmax=patterns(c,pair_edges=int(k))
        d=len(rhs);width=d+len(lo)+1
        w=[0]*width;inds=set()
        for i,x in u:
            assert i not in inds and 0<=i<width and type(x) is int
            inds.add(i);w[i]=x
        assert all(x>=0 for x in w[d:])
        for y in Y:
            assert dot(w,(1,*y[1:d],*y[d:],-y[0]))<=0
        margin=dot(w,(*rhs,*lo,-qmax))
        assert margin>0
        print(key,'matching size',k,'margin',margin)
assert len(full)==2 and sum(len(b)for b in cuts.values())==11
print('excluded in all branches',sorted(full),'mixed remaining',len(remain)-len(full))
