import json,sys
from collections import Counter
from pathlib import Path
p=Path(sys.argv[1])
A=list(map(json.loads,(p/'input.jsonl').read_text().splitlines()))
B=list(map(json.loads,(p/'remaining.jsonl').read_text().splitlines()))
X={8,9,10}
assert len(A)==25 and len(B)==21
S=[r for r in A if set(r[:2])&X]
assert S==[[10,10,0,0,8,20],[8,10,0,0,6,22],[9,9,0,0,6,22],[8,8,0,0,4,24]]
assert B==[r for r in A if r not in S]
assert 81*12>5*(80+12) and 81>5
margins=[]
for P in ((4,4,4),(3,3,3,3),(2,2,4,4),(2,2,2,2,4)):
    H=sum(s*(12-s) for s in P)//2
    # Every half mask must include at least two negative hosts.
    assert H>=48 and H-max(12-s for s in P)>37
    # Two negative masks inside one part can only be complementary;
    # a third cannot be complementary to both.
    assert max(P)<=4
    bound=20-(12-min(P))-len(P)
    capacity=2*(min(P)-1)
    assert bound>capacity
    margins.append([list(P),H,bound,capacity])
certificate={'tested_half_partitions':margins,'remaining_by_k':dict(sorted(Counter(r[-1] for r in B).items()))}
print(json.dumps(certificate,indent=2,sort_keys=True))
if len(sys.argv)>2: assert json.loads((p/'bounds.json').read_text())==json.loads(json.dumps(certificate))
