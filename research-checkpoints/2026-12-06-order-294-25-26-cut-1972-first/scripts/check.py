import json,sys
from pathlib import Path
from bipart_mask_lp import system

def check(edges,p,q,count,cert):
    R=[[int(k==i or k==j)for k in range(p+q)] for i,j in edges]
    A,b,e,m,_=system(R,p,17,count)
    Y=dict(cert)
    assert len(Y)==len(cert)
    assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in Y.items())
    assert sum(b[i]*x for i,x in Y.items())<0
    assert all(sum(A[i][j]*x for i,x in Y.items())>=0 for j in range(m))
    return m

k73=json.loads(Path(sys.argv[1]).read_text())
leaf=json.loads(Path(sys.argv[2]).read_text())[1]
assert check([(i,7+j)for i in range(7)for j in range(3)],7,3,172,k73)==437
assert check([(i,9+j)for i in range(6)for j in range(3)]+[(6+j,9+j)for j in range(3)],9,3,19,leaf)==738
small=[(B,l,(10*B+2*l)//3) for B in range(3,20) for l in range(20)
       if (7*B-l)%3==0 and 0 <= l <= 7*B and (10*B+2*l)//3<13]
assert small==[(3,0,10),(3,3,12)]
for q in (0,7):
    assert not [(u,w)for u in range(6)for w in (0,2,3,4,5)
                if 13*u+12*w+q<=61 and (112+q-2*(13*u+12*w))%11==0]
assert not [(u,w)for u in range(6)for w in (0,2,3,4,5)
            if 8<=13*u+12*w<=52 and (121-2*(13*u+12*w))%11==0]
print('two exact small leaf-base duals and the q=0, q=7 and q=9 packing checks replayed')
