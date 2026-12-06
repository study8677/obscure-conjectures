from pathlib import Path
from itertools import product
import json,sys
P=Path(sys.argv[1])
A=[json.loads(s) for s in (P/'input.jsonl').read_text().splitlines()]
V=json.loads((P/'prior-multisets.json').read_text())
assert len(A)==21
assert 2+24//2>12
assert 38>22
B=[]
for r in A:
    a,b,p,q,c,k=r
    if p or q:
        assert a==2 and b in (14,16) and p==0 and q>0
    else:
        B.append(r)
assert len(B)==8
D={}
for key,R in V.items():
    D[key]=[]
    for row in R:
        a=row['major_weights']
        E=[x for x in a if x%2==0]
        P0=[(x,) if x==12 else (0,x) for x in E]
        if any(not d or 2*max(d)<=sum(d) for d in product(*P0)): D[key].append(row)
assert [len(D[k]) for k in ('five_major_hosts','six_major_hosts')]==[6,14]
record={'ordinary_modes':B,'major_multisets':D}
print(json.dumps(record,sort_keys=True,indent=2))
if len(sys.argv)>2: assert json.loads((P/'bounds.json').read_text())==record
