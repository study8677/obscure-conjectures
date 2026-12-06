import ast,json,sys,gzip,hashlib
from collections import Counter
from pathlib import Path
from small_q10_cap19_target import input as bases, exact_system

def dual(M,S):
    A,b,e,n,_=M
    Y=dict(S)
    assert len(Y)==len(S)
    assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in Y.items())
    assert sum(b[i]*x for i,x in Y.items())<0
    assert all(sum(A[i][j]*x for i,x in Y.items())>=0 for j in range(n))

L=dict(json.loads(l)for l in gzip.decompress(Path(sys.argv[1]).read_bytes()).decode().splitlines())
n=0;remain=[]
for n,(_,R,p) in enumerate(bases(),1):
    i=n-1
    if i==25:
        assert not p and len(R)==10 and len(R[0])==5
        assert all(sum(row[j] for row in R)==4 for j in range(5))
        remain.append(i)
    else:
        dual(exact_system(R,p),L.pop(i))
assert n==39 and not L and remain==[25]
cases=[
 (7,[(0,1)]+[(i,j)for i in range(2,7)for j in (0,1)]),
 (12,[(0,1),(0,3),(1,3)]+[(i,j)for i in range(4,8)for j in (0,2)]+[(i,j)for i in range(8,12)for j in (1,2)])
]
L=[json.loads(l) for l in Path(sys.argv[2]).read_text().splitlines()]
for k,((d,I),(i,Y)) in enumerate(zip(cases,L,strict=True),1):
    assert i==k
    R=[[int(x in (u,v))for x in range(d)]for u,v in I]
    dual(exact_system(R,0),Y)

count=0
for line in Path(sys.argv[3]).read_text().splitlines():
    if not line.startswith('['):continue
    _,_,_,R=json.loads(line)
    assert len(R)==10
    assert all(sum(u is not v and sum(a*b for a,b in zip(u,v))==4 for v in R)==6 for u in R)
    count+=1
assert count>0
print(f'39 small graphs, 38 ordinary forms, two six-core forms; {count} enumerated exceptional orientations all pure q10')

p=Path(sys.argv[4])
data=gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes()
assert hashlib.sha256(data).hexdigest()==Path(sys.argv[5]).read_text().strip()
C=Counter()
for line in data.decode().splitlines()[1:]:
    _,H,L=ast.literal_eval(line)
    a,b=dict(H),dict(L)
    q=a.get(20,0);g=a.get(14,0)
    C[q]+=1
    assert a.get(18,0)==9+g-2*q and a.get(16,0)==113+q-2*g
    if q==10:
        assert g<=28 and a.get(18,0)<=17 and max(b)<=19
        assert b.get(15,0)<=1 and b.get(17,0)==0 and b.get(19,0)<=1
assert C=={0:259,1:73,2:11,3:1,10:29}
assert not[(u,w)for u in range(6)for w in (0,2,3,4,5)
           for g in [13*u+12*w] if 0<=g<=28 and (123-2*g)%11==0]
print('373 residual tables covered, including the last 29 q=10 tables')
