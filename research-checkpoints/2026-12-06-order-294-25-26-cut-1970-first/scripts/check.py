import json,sys
from pathlib import Path
from bipart_small_h19_more import system
shapes=[(7,3,[(i,7+j)for i in range(7)for j in range(3)]),
        (9,3,[(i,9+j)for i in range(6)for j in range(3)]+[(6+j,9+j)for j in range(3)])]
L=[json.loads(s)for s in Path(sys.argv[1]).read_text().splitlines()]
assert len(L)==2
for k,((p,q,I),(i,vals)) in enumerate(zip(shapes,L,strict=True)):
    R=[[int(x in (u,v))for x in range(p+q)]for u,v in I]
    A,b,e,n,_=system(R,p,19,25);Y=dict(vals)
    assert i==k and n==(478,801)[k] and len(Y)==len(vals)
    assert all(type(j) is int and type(x) is int and 0<=j<len(b) and (j<e or x>=0) for j,x in Y.items())
    assert sum(b[j]*x for j,x in Y.items())<0
    assert all(sum(A[j][m]*x for j,x in Y.items())>=0 for m in range(n))

expect={0:[],7:[(49,1,3),(60,0,5)],9:[(39,3,0),(50,2,2)],10:[],12:[(24,0,2)]}
for q,S in expect.items():
    P=sorted((g,u,w)for u in range(6)for w in (0,2,3,4,5)
             for g in [13*u+12*w] if g+q<=68 and (113+q-2*g)%11==0
             and 113+q-2*g>=0 and 9+g-2*q>=0)
    assert P==S
assert 33+22+7+(44*9+15)//16>85
assert 39+44+6>85 and 39+22+6+(38*9+15)//16>85
print('two exact cap-19 leaf forms and the packing/rank restrictions replayed')
