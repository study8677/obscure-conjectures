import json,sys
from pathlib import Path
from bipart_small_h19_more import system as bip,shapes
from small_q4_cap19 import input as cases,system

def check(V,mul):
    A,b,e,n,_=V;Y=dict(mul)
    assert len(Y)==len(mul)
    assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in Y.items())
    assert sum(b[i]*x for i,x in Y.items())<0
    assert all(sum(A[i][j]*x for i,x in Y.items())>=0 for j in range(n))

C=[json.loads(x)for x in Path(sys.argv[1]).read_text().splitlines()]
n=0
for n,(_,R) in enumerate(cases(),1):
    i,Y=C[n-1];assert i==n-1;check(system(R),Y)
assert n==len(C)==7
key,Y=json.loads(Path(sys.argv[2]).read_text())
_,R,p=next(s for s in shapes()if s[0]==key)
check(bip(R,p,19,25),Y)
assert [g for g in {13*u+12*w for u in range(6) for w in (0,2,3,4,5)} if g<=61 and (112-2*g)%11==0]==[]
assert [g for g in {13*u+12*w for u in range(6) for w in (0,2,3,4,5)} if g+3<=61 and (115-2*g)%11==0]==[52]
assert 63+11+(38+2)//3>85
print('eight exact small-base forms and rank arithmetic replayed')
