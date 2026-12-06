import gzip,json,sys
from pathlib import Path
from small_q14_cap17_cpp import input as bases, exact_system

def check(M,S):
    A,b,e,n,_=M
    Y=dict(S)
    assert len(Y)==len(S)
    assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in Y.items())
    assert sum(b[i]*x for i,x in Y.items())<0
    assert all(sum(A[i][j]*x for i,x in Y.items())>=0 for j in range(n))

L=dict(json.loads(l) for l in gzip.decompress(Path(sys.argv[1]).read_bytes()).decode().splitlines())
n=0
remain=[]
for n,(_,R,p) in enumerate(bases(),1):
    i=n-1
    if i in (30,31):
        assert not p and len(R[0])==(5 if i==30 else 6)
        assert len(R)==(10 if i==30 else 12)
        assert all(sum(row[j]for row in R)==4 for j in range(len(R[0])))
        remain.append((i,len(R)))
    else:
        check(exact_system(R,p),L.pop(i))
assert n==49 and not L and remain==[(30,10),(31,12)]

A=[
 (8,6,[(i,j)for i in range(6)for j in (6,7)]),
 (7,0,[(0,1)]+[(i,j)for i in range(2,7)for j in (0,1)]),
 (12,0,[(0,1),(0,3),(1,3)]+[(i,j)for i in range(4,8)for j in (0,2)]+[(i,j)for i in range(8,12)for j in (1,2)])
]
L=[json.loads(l) for l in Path(sys.argv[2]).read_text().splitlines()]
A.append((10,0,[(0,1),(1,2)]+[(i,j)for i in range(3,5)for j in (0,1)]+[(i,j)for i in range(5,8)for j in (0,2)]+[(i,j)for i in range(8,10)for j in (1,2)]))
assert len(L)==4
for k,((d,p,I),(i,S)) in enumerate(zip(A,L,strict=True)):
    assert i==k
    R=[[int(x in (u,v))for x in range(d)]for u,v in I]
    check(exact_system(R,p),S)
print(f'{n} ordinary graphs, 47 small-graph forms and four six-core forms replayed; only the pure cases {remain} retained')
