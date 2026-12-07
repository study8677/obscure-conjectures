"""Verify refined two-site orbit duals and the pinned input digest."""
import base64,json,runpy,sys,zlib
from hashlib import sha256
from pathlib import Path
P=Path(__file__).resolve().parents[1]
C=P/'certificates';M=json.loads((C/'census.json').read_text())
raw=zlib.decompress(base64.b64decode((C/'input.b64').read_text().strip(),validate=True))
assert sha256(raw).hexdigest()==M['input_sha256']
R=[tuple(z)for z in json.loads(raw)]
assert R==sorted(set(R))
if sys.argv[1:]==['--check-input']:
    argv=sys.argv
    try:
        sys.argv=argv[:1]
        Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-three-side-orbit-census/scripts/check.py'))
    finally:
        sys.argv=argv
    assert R==sorted(Q['S'])
else:
    assert not sys.argv[1:]
O=runpy.run_path(str(P/'scripts/orbits.py'))
entries=json.loads((C/'duals.json').read_text())
seen=set()
for t,certificate in entries:
    key=tuple(t)
    a,b,p,N,k=key
    assert a==2 and key in R and key not in seen
    seen.add(key)
    actual=set(O['shapes'](b,N,p,k))
    got={tuple(tuple(g)for g in n)for n,w in certificate}
    assert len(got)==len(certificate) and got==actual,(key,len(got),len(actual))
    for n,w in certificate:
        n=tuple(tuple(g)for g in n)
        A=O['cols'](n)
        b0=O['rhs'](n,k)
        if w=='empty':
            assert not A or b0 is None
            continue
        assert b0 is not None and len(w)==len(b0)
        eq=O['eqn'](n)
        assert all(type(z) is int for z in w) and min(w[eq:])>=0
        dot=lambda v:sum(x*y for x,y in zip(w,v,strict=True))
        assert dot(b0)>0 and all(dot(r)<=0 for r in A),key
S=[z for z in R if z not in seen]
out=dict(input=len(R),excluded=len(seen),shape_certificate_count=sum(len(z[1])for z in entries),remaining=len(S),
         remaining_sha256=sha256(json.dumps(S,separators=(',',':')).encode()).hexdigest())
assert out=={k:v for k,v in M.items()if k!='input_sha256'},out
print(out)
print('PASS: split two-site orbit equality certificates')
