"""Replay reserved leaves and the exact degree-five triangle/block census."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import base64,json,runpy,subprocess,sys,zlib
P=Path(__file__).resolve().parents[1]
C=P/'certificates'
M=json.loads((C/'census.json').read_text())
raw=zlib.decompress(base64.b64decode(''.join((C/f).read_text().strip() for f in M['input_parts']),validate=True))
assert sha256(raw).hexdigest()==M['input_sha256']
R=[tuple(z)for z in json.loads(raw)]
assert R==sorted(set(R))
if sys.argv[1:]==['--check-input']:
    argv=sys.argv
    try:
        sys.argv=argv[:1]
        Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-mixed-three-four-blocks/scripts/check.py'),run_name='__replay__')
    finally:
        sys.argv=argv
    assert R==sorted(Q['S'])
else:
    assert not sys.argv[1:]
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=''.join(' '.join(map(str,z))+'\n' for z in R),text=True)
W=[tuple(map(int,s.split())) for s in out.splitlines()]
assert all(len(z)==8 and z[5] in (0,1) for z in W)
assert [z[:5] for z in W]==R
X=[z[:5] for z in W if z[5]]
F=[z for z in X if z[0]==6]
assert set(F)=={(6,18,5,83,15),*((6,18,6,N,15) for N in (86,87,88,90))}

def triangle_bound(e):
    ell=12-e
    return comb(14,2)+comb(e-1,2)+4*ell+ell*min(e-1,9)+comb(ell,2)
assert [e for e in range(1,13) if triangle_bound(e)>=169+e]==list(range(1,6))
assert triangle_bound(5)==174
counts=[(x,y,z)for x,y,z in product(range(29),repeat=3) if x+2*y+3*z==28 and y+3*z==21]
assert counts and min(x+y+z for x,y,z in counts)==12
assert (18-(90-83))>=11 and 3+(90-83)<13
assert all(2*comb(7*n//5,2)>21*n for n in range(11,16) if 7*n%5==0)

def deficits(s,lo=1):
    if s==0: yield ()
    else:
        for r in range(lo,s+1):
            for tail in deficits(s-r,r):
                yield (r,*tail)
for N in (86,87,88,90):
    for delta in deficits(90-N):
        t=len(delta)
        n=18-t
        assert 2*(13-t)>n
        for r in product(*(range(8+d) for d in delta)):
            m5=7*n+sum(r)
            if m5%5:continue
            assert 2*comb(m5//5,2)>21*n+2*sum(comb(z,2) for z in r)

S=[z for z in X if z[0]!=6]
out=dict(input=len(R),reserved_leaf_excluded=len(R)-len(X),six_side_excluded=len(F),remaining=len(S),
         reserved_leaf_exclusions_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0]for z in W if not z[5]).items())),
         base_sizes=[min(z[0]+z[1] for z in S),max(z[0]+z[1] for z in S)],
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out=={k:v for k,v in M.items() if k not in ('input_sha256','input_parts')},out
print(out)
print('PASS: reserved leaves and degree-five block counts eliminate every six-site side')
