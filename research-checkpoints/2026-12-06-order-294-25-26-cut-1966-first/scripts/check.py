import json,sys
from pathlib import Path
from bipart_mask_lp import system
cases=[
 (7,3,[(i,7+j)for i in range(7)for j in range(3)]),
 (9,3,[(i,9+j)for i in range(6)for j in range(3)]+[(6+j,9+j)for j in range(3)])]
L=[json.loads(s)for s in Path(sys.argv[1]).read_text().splitlines()]
assert len(L)==2
for k,((p,q,I),(i,vals))in enumerate(zip(cases,L,strict=True)):
    R=[[int(x in (u,v))for x in range(p+q)]for u,v in I]
    A,b,e,n,_=system(R,p,21,172);Y=dict(vals)
    assert i==k and n==(513,862)[k] and len(Y)==len(vals)
    assert all(type(j)is int and type(x)is int and 0<=j<len(b) and (j<e or x>=0)for j,x in Y.items())
    assert sum(b[j]*x for j,x in Y.items())<0
    assert all(sum(A[j][m]*x for j,x in Y.items())>=0 for m in range(n))

def P(q):
    return [(g,u,w,115+q-2*g,7+g-2*q)
            for u in range(7)for w in (0,2,3,4,5,6)
            for g in [13*u+12*w] if g+q<=81 and 115+q-2*g>=0
            and (115+q-2*g)%11==0 and 7+g-2*q>=0]
assert P(0)==[(52,4,0,11,59)]
assert 52+11+(3*59+6)//7>85
assert sorted(P(7))==[(39,3,0,44,32),(50,2,2,22,43),(61,1,4,0,54)]
assert 39+44+7>85 and 39+22+7+(43*9+15)//16>85
assert P(9)==[(62,2,3,0,51)]
assert sorted(P(10))==[(13,1,0,99,0),(24,0,2,77,11)]
assert 13+77>85
assert P(12)==[(36,0,3,55,19)]
assert sorted(P(14))==[(26,2,0,77,5),(37,1,2,55,16),(48,0,4,33,27)]
assert 26+33+14+(27*9+15)//16>85
print('two exact cap21 leaf forms and cut1966 packing/rank checks replayed')
