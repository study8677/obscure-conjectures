from collections import Counter
import json
from pathlib import Path
import sys
from general import go
from marks import model
R,C=go()
assert len(R)==146 and Counter(r[-1] for r in R)=={16:7,18:139}
assert C=={"triangle":1020,"deficit":189,"wedge":571}
Y=list(map(json.loads,Path(sys.argv[1]).read_text().splitlines()))
assert len(Y)==len(R)
for i,(row,(idx,ys)) in enumerate(zip(R,Y)):
    assert i==idx and len(dict(ys))==len(ys)
    A,b,E,N=model(*row)
    assert all(type(j) is int and type(y) is int and 0<=j<len(A) and
               (j<E or y>=0) for j,y in ys)
    assert sum(b[j]*y for j,y in ys)<0
    assert all(sum(A[j][c]*y for j,y in ys)>=0 for c in range(N))
assert (40-17+1)//2*2==24
assert 80*20==1600
print('146 exact forms; every high has mixed degree at least 20.')
