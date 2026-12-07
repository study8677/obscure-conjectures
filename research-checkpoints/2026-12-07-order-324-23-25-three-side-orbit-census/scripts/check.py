"""Exact replay of concrete three-site orbit certificates."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import base64,json,runpy,zlib
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-near-full-negative-marks/scripts/check.py'))
R=Q['S']
G=runpy.run_path(str(P/'scripts/shapes.py'))
O=runpy.run_path(str(P/'scripts/orbits.py'))
C=P/'certificates'
M=json.loads((C/'census.json').read_text())
raw=zlib.decompress(base64.b64decode(''.join((C/f).read_text().strip() for f in M['certificate_parts']),validate=True))
assert sha256(raw).hexdigest()==M['certificate_sha256']
entries=json.loads(raw)
groups=defaultdict(set)
for a,b,p,N,k in R:
    if a==3:groups[b,N].add((p,k))
D={}
seen=set()
for t,certificate in entries:
    key=tuple(t)
    a,b,p,N,k=key
    assert a==3 and key in R and key not in seen
    seen.add(key)
    if (b,N) not in D:
        d=defaultdict(set)
        for b0,p0,N0,k0,n in G['shapes'](b,N,groups[b,N]):
            assert (b0,N0)==(b,N)
            d[p0,k0].add(n)
        D[b,N]=d
    actual=D[b,N][p,k]
    got={tuple(n)for n,w in certificate}
    assert len(got)==len(certificate) and got==actual,(key,len(got),len(actual))
    for n,w in certificate:
        n=tuple(n)
        A=O['cols'](n)
        b0=O['rhs'](n,k)
        if w=='empty':
            assert not A or b0 is None
            continue
        assert b0 is not None and len(w)==len(b0)
        assert all(type(z) is int for z in w) and min(w[11:])>=0
        dot=lambda v:sum(x*y for x,y in zip(w,v,strict=True))
        assert dot(b0)>0 and all(dot(r)<=0 for r in A),key
S=[z for z in R if z not in seen]
out=dict(input=len(R),excluded=len(seen),shape_free=sum(not z[1]for z in entries),orbit_certified=sum(bool(z[1])for z in entries),
         shape_certificates=sum(len(z[1])for z in entries),remaining=len(S),
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out=={k:v for k,v in M.items()if k not in ('certificate_parts','certificate_sha256')},out
print(out)
print('PASS: exact three-site orbit certificates')
