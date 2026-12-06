from pathlib import Path
from collections import Counter
import json,sys
from general import go
from marks import model
R,C=go()
assert len(R)==100 and C=={'triangle':92,'deficit':22}
P=Path(sys.argv[1])
D=list(map(json.loads,(P/'dual.jsonl').read_text().splitlines()))
Y=dict(D)
assert len(D)==len(Y)==63 and all(type(i) is int and 0<=i<len(R)for i in Y)
U=[]
for i,r in enumerate(R):
    if i not in Y:U.append(r);continue
    A,B,E,N=model(*r);d=Y[i]
    assert len(dict(d))==len(d)
    assert all(type(j) is int and type(v) is int and 0<=j<len(B) and (j<E or v>=0)for j,v in d)
    assert sum(v*B[j]for j,v in d)<0
    assert all(sum(v*A[j][k]for j,v in d)>=0 for k in range(N))
assert len(U)==37 and all(b<=29 for a,b,p,q,c,k in U)
S=[r for r in U if r[1]<=23]
assert len(S)==26
assert all(a<=3 and 6<=b<=23 and not (p or q or c) and a%2!=b%2 for a,b,p,q,c,k in S)
record={'pure_full_bound':U,'after_host_caps':S,'port_counts':dict(sorted(Counter(r[0]for r in S).items()))}
print(json.dumps(record,indent=2,sort_keys=True))
if len(sys.argv)>2:assert json.loads((P/'roster.json').read_text())==json.loads(json.dumps(record))
