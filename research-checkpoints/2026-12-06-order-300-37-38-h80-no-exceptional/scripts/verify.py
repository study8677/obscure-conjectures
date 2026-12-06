from pathlib import Path
from collections import Counter
import sys, json
from local import model

rows=Path(sys.argv[1]).read_text().splitlines()
lines=[s.split() for s in rows if s.startswith('COMP ')]
duals=[json.loads(s) for s in Path(sys.argv[2]).read_text().splitlines()]
assert len(lines)==len(duals)==42
assert len({tuple(a) for a in lines})==42
assert Counter((int(a[1]),int(a[2])) for a in lines)=={
 (12,21):7,(14,22):7,(14,24):1,(16,22):16,(16,23):10,(16,27):1}
for i,(a,(j,dual)) in enumerate(zip(lines,duals)):
    assert i==j
    n=int(a[2]); r=list(map(int,a[3:])); assert len(r)==8*n
    A,b,E,N=model([r[k:k+8] for k in range(0,len(r),8)])
    assert len(dict(dual))==len(dual)
    assert all(type(k) is int and type(y) is int and 0<=k<len(b) and
               (k<E or y>=0) for k,y in dual)
    assert sum(b[k]*y for k,y in dual)<0
    assert all(sum(y*A[k][col] for k,y in dual)>=0 for col in range(N))
print('42 exact certificates; no E6/E7 high component survives.')
