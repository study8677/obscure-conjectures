from pathlib import Path
import json,sys
from small_q4_cap23 import input as bases,system
data=[json.loads(l)for l in Path(sys.argv[1]).read_text().splitlines()]
k=0
for k,(_,R) in enumerate(bases(),1):
    i,S=data[k-1];Y=dict(S)
    A,b,e,m,_=system(R)
    assert i==k-1 and len(Y)==len(S)
    assert all(type(i) is int and type(v) is int and 0<=i<len(b) and (i<e or v>=0) for i,v in Y.items())
    assert sum(b[i]*v for i,v in Y.items())<0
    assert all(sum(A[i][j]*v for i,v in Y.items())>=0 for j in range(m))
assert k==len(data)==7
