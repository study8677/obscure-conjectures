from collections import Counter
import json
from pathlib import Path
import sys
from general import go
from marks import model
cert=Path(sys.argv[1])
R,C=go()
assert len(R)==990 and C=={'triangle':1020,'wedge':580,'deficit':189}
Y=list(map(json.loads,cert.read_text().splitlines()))
W=dict(Y)
assert len(Y)==len(W)==961 and all(type(j) is int and 0<=j<len(R) for j in W)
open_modes=[]
for i,row in enumerate(R):
    if i not in W:
       open_modes.append(row);continue
    ys=W[i]
    assert len(dict(ys))==len(ys)
    A,b,E,N=model(*row)
    assert all(type(j) is int and type(y) is int and 0<=j<len(A) and
               (j<E or y>=0) for j,y in ys)
    assert sum(b[j]*y for j,y in ys)<0
    assert all(sum(A[j][c]*y for j,y in ys)>=0 for c in range(N))
unresolved=list(map(json.loads,(cert.parent/'open.jsonl').read_text().splitlines()))
assert list(map(list,open_modes))==unresolved
assert Counter(row[-1] for row in open_modes)=={20:3,22:13,24:11,26:2}
print('961 exact forms; 29 ordinary marked-edge modes remain unexcluded.')
