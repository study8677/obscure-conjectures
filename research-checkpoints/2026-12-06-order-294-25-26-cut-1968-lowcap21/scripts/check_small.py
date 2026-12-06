from pathlib import Path
import json,sys
from small_q4_cap21_free import input as bases,system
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
assert not [(u,w)for u in range(6)for w in (0,2,3,4,5,6)
            if 13*u+12*w+3<=75 and 117-2*(13*u+12*w)>=0 and (117-2*(13*u+12*w))%11==0]
print('seven ordinary forms and q=3 packing check replayed')
