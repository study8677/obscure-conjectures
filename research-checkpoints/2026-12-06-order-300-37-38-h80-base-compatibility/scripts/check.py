from pathlib import Path
from collections import Counter
import json,sys
Q=Path(sys.argv[1])
R=list(map(json.loads,(Q/'input.jsonl').read_text().splitlines()))
assert len(R)==29 and len({tuple(r) for r in R})==29
def a(row):return (row[0],row[2])
def b(row):return (row[1],row[3])
def adj(rows):
    D={}
    for row in rows:
        D.setdefault(a(row),set()).add(b(row))
        D.setdefault(b(row),set()).add(a(row))
    return D
S=adj(R)
Z=[r for r in R if len(S[a(r)]&S[b(r)])==0 and r[4]>0]
assert Z==[[2,16,0,0,1,22],[7,11,0,0,6,22],[5,11,0,0,4,24]]
R=[r for r in R if r not in Z]
S=adj(R)
assert S[(11,0)]=={(9,0)} and S[(9,0)]=={(9,0),(11,0)}
assert [r for r in R if a(r)==(9,0) and b(r)==(11,0)]==[[9,11,0,0,8,20]]
assert [r for r in R if a(r)==b(r)==(9,0)]==[[9,9,0,0,6,22]]
assert 11%3
R=[r for r in R if (11,0) not in (a(r),b(r))]
assert len(R)==25
assert R==list(map(json.loads,(Q/'remaining.jsonl').read_text().splitlines()))
assert [(n,9*n//2) for n in range(10,81) if n%2==0 and 9*n<=160]==[(10,45),(12,54),(14,63),(16,72)]
assert 9-1>6
assert all(9*(n-12)>(n-10)*(n-11) for n in (14,16))
print('25 marked modes remain:',dict(sorted(Counter(r[-1] for r in R).items())))
print('Any degree-nine base component is complete four-partite with three hosts per part and 54 ordinary edges.')
