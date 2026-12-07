"""Exact orbit-by-orbit triangle and contrast check for concrete two-side hosts."""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
import json,base64,zlib,sys,runpy
P=Path(__file__).resolve().parents[1]
root=P.parent/'2026-12-07-order-324-23-25-two-side-exact-modes'
Q=runpy.run_path(str(root/'scripts/check.py'),run_name='__two_side_modes__')
from types import SimpleNamespace
C=SimpleNamespace(**runpy.run_path(str(P/'scripts/constraints.py')))
C.possible=Q['shapes']
D=P/'certificates';M=json.loads((D/'census.json').read_text())
raw=zlib.decompress(base64.b64decode(''.join((D/f).read_text().strip()for f in M['parts']),validate=True))
assert sha256(raw).hexdigest()==M['sha256']
T=defaultdict(set)
for a,b,p,N,k in Q['left']:
    assert a==2
    for n in C.possible(b,N,p):T[n].add(k)
keep={n:S.copy()for n,S in T.items()}
seen=set();num=0
for n,proof in json.loads(raw):
    n=tuple(n);assert n in T and n not in seen;seen.add(n)
    A=C.cols(n)
    if proof is None:
        assert not A or C.rhs(n,0)is None
        keep[n]=set();continue
    u=C.rhs(n,0);e=tuple(x-y for x,y in zip(C.rhs(n,1),u,strict=True))
    for w in proof:
        assert len(w)==len(u) and all(type(x)is int for x in w) and min(w[6:])>=0
        dot=lambda z:sum(a*b for a,b in zip(w,z,strict=True))
        assert all(dot(r)<=0 for r in A)
        off,slope=dot(u),dot(e)
        keep[n]={k for k in keep[n]if off+slope*k<=0}
        num+=1
R=[r for r in Q['left'] if any(r[4]in keep[n]for n in C.possible(r[1],r[3],r[2]))]
out={'concrete_hosts':len(T),'certified_hosts':len(seen),'duals':num,'two_side_input':len(Q['left']),
     'two_side_remaining':len(R),'all_remaining':Q['c']['all_remaining']-len(Q['left'])+len(R)}
assert out=={k:v for k,v in M.items()if k not in ('parts','sha256')}
print(out)
print('PASS: 652 two-side tuples remain after exact concrete-host orbit cuts')
