import json,sys
from pathlib import Path
from model import model,dot
cases=[l.split() for l in Path(sys.argv[1]).read_text().splitlines()if l.startswith('COMP ')]
R=list(map(json.loads,Path(sys.argv[2]).read_text().splitlines()))
assert len(cases)==len(R)==2
for i,(parts,(j,Y)) in enumerate(zip(cases,R,strict=True)):
    assert i==j
    _,mx,n,*r=parts
    n=int(n);assert len(r)==n*8
    g=[tuple(map(int,r[k:k+8]))for k in range(0,len(r),8)]
    A,B,E,M=model(g)
    assert len(dict(Y))==len(Y)
    assert all(type(t)is int and type(y)is int and 0<=t<len(B) and (t<E or y>=0)for t,y in Y)
    assert sum(B[t]*y for t,y in Y)<0
    assert all(sum(A[t][l]*y for t,y in Y)>=0 for l in range(M))
    print("Excluded",i,"vertices",n,"maximum high degree",mx)
