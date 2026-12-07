"""Exact three-site extension with pinned input and optional provenance replay."""
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
from math import isqrt
import base64,json,runpy,sys,zlib
P=Path(__file__).resolve().parents[1]
C=P/'certificates';M=json.loads((C/'census.json').read_text())
def deco(s):
    return zlib.decompress(base64.b64decode(s,validate=True))
raw=deco((C/'input.b64').read_text().strip())
assert sha256(raw).hexdigest()==M['input_sha256']
R=[tuple(z)for z in json.loads(raw)]
assert R==sorted(set(R))
if sys.argv[1:]==['--check-input']:
    argv=sys.argv
    try:
        sys.argv=argv[:1]
        Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-split-two-side-orbits/scripts/check.py'),run_name='__replay__')
    finally:
        sys.argv=argv
    assert R==sorted(Q['S'])
else:
    assert not sys.argv[1:]
G=runpy.run_path(str(P/'scripts/shapes.py'))
O=[runpy.run_path(str(P/'scripts'/name)) for name in ('orbits.py','negcaps.py')]
raw=deco(''.join((C/f).read_text().strip()for f in M['parts']))
assert sha256(raw).hexdigest()==M['certificate_sha256']
entries=json.loads(raw)
seen=set()
groups=defaultdict(set)
for a,b,p,N,k in R:
    if a==3:groups[b,N].add((p,k))
D={};counts=Counter()
for mode,t,certificate in entries:
    key=tuple(t);a,b,p,N,k=key
    assert mode in (0,1) and a==3 and key in R and key not in seen
    seen.add(key);counts[mode]+=1
    if (b,N) not in D:
        h=defaultdict(set)
        for b0,p0,N0,k0,n in G['shapes'](b,N,groups[b,N]):
            assert (b0,N0)==(b,N)
            h[p0,k0].add(n)
        D[b,N]=h
    actual=D[b,N][p,k]
    got={tuple(n)for n,w in certificate}
    assert len(got)==len(certificate) and got==actual,(key,len(got),len(actual))
    for n,w in certificate:
        n=tuple(n)
        A=O[mode]['cols'](n)
        b0=O[mode]['rhs'](n,k)
        if w=='empty':
            assert not A or b0 is None
            continue
        assert b0 is not None and len(w)==len(b0)
        assert all(type(z) is int for z in w) and min(w[11:])>=0
        dot=lambda v:sum(x*y for x,y in zip(w,v,strict=True))
        assert dot(b0)>0 and all(dot(r)<=0 for r in A),key
S=[z for z in R if z not in seen]
out=dict(input=len(R),excluded=len(seen),standard_profiles=counts[0],strengthened_profiles=counts[1],
         concrete_certificates=sum(len(z[2])for z in entries),remaining=len(S),
         remaining_sha256=sha256(json.dumps(S,separators=(',',':')).encode()).hexdigest())
assert out=={k:v for k,v in M.items()if k not in ('parts','input_sha256','certificate_sha256')},out
print(out)
print('PASS: extension and strengthened three-site orbit certificates')
