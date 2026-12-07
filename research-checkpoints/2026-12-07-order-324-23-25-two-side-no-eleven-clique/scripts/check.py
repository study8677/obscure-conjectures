from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import json,runpy

P=Path(__file__).resolve().parents[1]
R=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-two-side-coexistence/scripts/check.py'))['keep']
C=SimpleNamespace(**runpy.run_path(str(P/'scripts/constraints.py')))
@lru_cache(None)
def shapes(b,N,p,k):
    c=N-b
    if not 1<=c<=b:return ()
    cut=15 if b+2<26 else 14
    out=[]
    for d in range(c,min(17,b)+1):
        e=N-d
        if not d<=e<=min(17,b) or not all(f<cut or f==k for f in (d,e)):continue
        A=d-9+F(d-c,8)+F(c,7)
        B=e-9+F(e-c,8)+F(c,7)
        det=A*B-F(c*c,49)
        mode=1 if det<0 else (1+(det>0) if A+B>0 else 0)
        if mode==p:out.append((d-c,e-c,c))
    return tuple(out)

W=defaultdict(set)
for a,b,p,N,k in R:
    assert a==2
    for n in shapes(b,N,p,k):W[n].add(k)
after_cap=sum(bool(shapes(b,N,p,k)) for a,b,p,N,k in R)
keep={n:S.copy() for n,S in W.items()}
seen=set()
num=0
for n,proof in json.loads((P/'certificates/duals.json').read_text()):
    n=tuple(n);assert n in W and n not in seen;seen.add(n)
    A=C.cols(n)
    if proof is None:
        assert not A
        keep[n]=set();continue
    assert A
    u=C.rhs(n,0)
    slope=tuple(x-y for x,y in zip(C.rhs(n,1),u,strict=True))
    for w in proof:
        assert len(w)==len(u) and all(type(x)is int for x in w) and min(w[6:])>=0
        dot=lambda z:sum(x*y for x,y in zip(w,z,strict=True))
        assert all(dot(z)<=0 for z in A)
        x,y=dot(u),dot(slope)
        prior=keep[n]
        keep[n]={k for k in prior if x+y*k<=0}
        assert len(keep[n])<len(prior)
        num+=1
out=[(a,b,p,N,k) for a,b,p,N,k in R if any(k in keep[n] for n in shapes(b,N,p,k))]
s=dict(input=len(R),after_degree_cap=after_cap,remaining=len(out),concrete=len(W),duals=num,
       remaining_sha256=sha256(json.dumps(sorted(out),separators=(',',':')).encode()).hexdigest())
assert s==json.loads((P/'certificates/census.json').read_text()),s
print(s)
print('PASS: weighted degrees and no-eleven-clique orbit cuts leave 231 two-side tuples')
