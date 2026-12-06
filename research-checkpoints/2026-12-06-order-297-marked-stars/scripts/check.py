import json,sys
from pathlib import Path
from mark import model
p=Path(sys.argv[1])
R=[tuple(map(int,l.split()))for l in (p/'triangles.txt').read_text().splitlines()]
assert len(R)==len(set(R))==45
L=list(map(json.loads,(p/'dual.jsonl').read_text().splitlines()))
assert len({i for i,_ in L})==len(L)
D=dict(L); counters=[0,0,0]
for i,(a,b,c,k) in enumerate(R):
    X=model(a,b,c,k)
    if X is None:
        assert i not in D
        counters[0]+=1
        continue
    if i not in D:
        counters[2]+=1
        print(a,b,c,k)
        continue
    A,B,e,n=X
    y=D.pop(i)
    assert len(dict(y))==len(y)
    assert all(type(j) is int and type(t) is int and 0<=j<len(A) and (j<e or t>=0)for j,t in y)
    assert sum(B[j]*t for j,t in y)<0
    assert all(sum(A[j][v]*t for j,t in y)>=0 for v in range(n))
    counters[1]+=1
assert not D and sum(counters)==45
print("deficit, exact dual, retained:", *counters)
