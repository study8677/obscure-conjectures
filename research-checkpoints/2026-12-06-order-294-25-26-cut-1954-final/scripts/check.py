import ast
import gzip
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path
from frame import build, rhs, verify, hvals, model, layouts

ledger, digest, cert=map(Path,sys.argv[1:])
raw=ledger.read_bytes()
if ledger.suffix==".gz":
    raw=gzip.decompress(raw)
assert hashlib.sha256(raw).hexdigest()==digest.read_text().strip()
M=[]
for layout in layouts:
    P,S=model(layout)
    A,E,V,bs=build(P,S)
    if any((P,V)==(J[0],J[3]) for J in M):
        continue
    M.append((P,A,E,V,bs))
assert len(M)==2 and [len(x[0]) for x in M]==[87,80]
Y=json.loads(cert.read_text())
assert list(map(len,Y))==[2,2]
for (P,A,E,V,bs),forms in zip(M,Y,strict=True):
    for y in forms:
        assert len(dict(y))==len(y)
        assert all(type(i) is int and type(m) is int and 0<=i<len(A)
                   and (i<E or m>=0) for i,m in y)
        assert all(sum(A[i][j]*m for i,m in y)>=0 for j in range(len(P)))
seen=set()
C=Counter()
for l in raw.decode().splitlines():
    a,b,*_=ast.literal_eval(l)
    assert dict(a)=={14:60,16:11,18:41,20:10}
    assert b not in seen
    seen.add(b)
    b=dict(b)
    assert b and b.keys()<=set(hvals) and all(n>0 for n in b.values())
    assert sum(b.values())==172 and sum(t*n for t,n in b.items())==1954
    for (P,A,E,V,bs),forms in zip(M,Y,strict=True):
        d=rhs(b,V,bs)
        assert any(sum(d[i]*m for i,m in y)<0 for y in forms)
    C[max(b)]+=1
assert C=={13:460,15:2841,17:1417,19:13}
print("All 4,731 histograms excluded by four exact integer frame certificates.")
