import json
from pathlib import Path
import sys

from bipart_mask_lp import system as bip
from small_q4_cap17_o19_o2 import input as bases, system

def check(data,y):
    A,b,e,m,_ = data
    Y=dict(y)
    assert len(Y)==len(y)
    assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in Y.items())
    assert sum(b[i]*x for i,x in Y.items())<0
    assert all(sum(A[i][j]*x for i,x in Y.items())>=0 for j in range(m))

cert=[json.loads(l) for l in Path(sys.argv[1]).read_text().splitlines()]
i=0
for i,(_,R) in enumerate(bases(),1):
    k,y=cert[i-1]
    assert k==i-1
    check(system(R),y)
assert i==len(cert)==7
edges=[(i,9+j) for i in range(6) for j in range(3)]+[(6+j,9+j)for j in range(3)]
R=[[int(k==i or k==j)for k in range(12)] for i,j in edges]
k,y=json.loads(Path(sys.argv[2]).read_text())
assert k==0
check(bip(R,9,17,19),y)
for q in range(1,5):
    P=[(13*u+12*w,u,w)for u in range(5)for w in range(5)
       if w!=1 and 13*u+12*w+q<=54 and (111+q-2*(13*u+12*w))%11==0
       and 11+13*u+12*w-2*q>=0]
    assert sorted(P)==([(13,1,0),(24,0,2)] if q==3 else [])
print('seven small bases, one three-leaf base, and all four packing classes verified')
