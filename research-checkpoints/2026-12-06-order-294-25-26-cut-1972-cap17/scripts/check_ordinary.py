from small_q9_cap17_o19_o2_full import input as cases, exact_system
import json,gzip,sys
from pathlib import Path
L=[json.loads(l) for l in gzip.decompress(Path(sys.argv[1]).read_bytes()).decode().splitlines()]
i=0
for i,(_,R,p) in enumerate(cases(),1):
    k,mul=L[i-1];D=dict(mul)
    E,b,e,n,_=exact_system(R,p)
    assert k==i-1 and len(D)==len(mul)
    assert all(type(j) is int and type(x) is int and 0<=j<len(b) and (j<e or x>=0) for j,x in D.items())
    assert sum(b[j]*x for j,x in D.items())<0
    assert all(sum(E[j][c]*x for j,x in D.items())>=0 for c in range(n))
assert i==len(L)==32
print('32 ordinary-base exact forms replayed at low cap 17')
