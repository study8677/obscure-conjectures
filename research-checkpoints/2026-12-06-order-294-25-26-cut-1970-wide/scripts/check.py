import ast,gzip,hashlib,json,sys
from collections import Counter
from pathlib import Path
from bipart_mask_lp import system as bip
from small_q4_cap17_free import input as bases,system

def check(M,S):
    A,b,e,n,_=M;Y=dict(S)
    assert len(Y)==len(S)
    assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in Y.items())
    assert sum(b[i]*x for i,x in Y.items())<0
    assert all(sum(A[i][j]*x for i,x in Y.items())>=0 for j in range(n))
L=[json.loads(l)for l in Path(sys.argv[1]).read_text().splitlines()]
n=0
for n,(_,R) in enumerate(bases(),1):
    i,S=L[n-1]
    assert i==n-1
    deg=[sum(row[j]for row in R)for j in range(len(R[0]))]
    assert sum(28-sum(a*b for a,b in zip(row,deg))==20 for row in R)!=1
    check(system(R),S)
assert n==len(L)==7
cases=[[(i,9+j)for i in range(9)for j in range(3)],
       [(i,9+j)for i in range(7)for j in range(3)]+[(7,9),(8,9)]]
L=[json.loads(l)for l in Path(sys.argv[2]).read_text().splitlines()]
assert len(L)==2
for i,(edges,(k,S)) in enumerate(zip(cases,L,strict=True)):
    assert i==k
    R=[[int(j in (u,v))for j in range(12)] for u,v in edges]
    check(bip(R,9,21,172),S)
p=Path(sys.argv[3])
s=gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes()
assert hashlib.sha256(s).hexdigest()==Path(sys.argv[4]).read_text().strip()
C=Counter()
for row in s.decode().splitlines()[1:]:
    _,H,L=ast.literal_eval(row);a,b=dict(H),dict(L)
    q=a.get(20,0);C[q]+=1
    if q==0:assert max(b)<=21
    if q==1:assert max(b)<=19
    if 2<=q<=4:assert max(b)<=17
assert C=={0:259,1:73,2:11,3:1,10:29}
assert not [(u,w) for u in range(6)for w in (0,2,3,4,5)
            if 13*u+12*w<=68 and 113-2*(13*u+12*w)>=0
            and (113-2*(13*u+12*w))%11==0]
assert [g for g in {13*u+12*w for u in range(6)for w in (0,2,3,4,5)}
        if g+3<=68 and 116-2*g>=0 and (116-2*g)%11==0]==[36]
assert not [(s,j,e)for s in range(3)for j in (0,2)for e in range(3)
            if 9*s+8*j+10*e==21]
print('nine small-base forms replayed; 344 of 373 residual histograms covered')
