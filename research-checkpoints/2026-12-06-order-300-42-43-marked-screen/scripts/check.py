import gzip,json,sys
from fractions import Fraction as F
from pathlib import Path
from general import go
from marks import model
p=Path(sys.argv[1])
R,C=go()
assert len(R)==1528
Y=list(map(json.loads,gzip.decompress(b''.join(f.read_bytes()for f in sorted(p.glob('dual-*.gzpart')))).splitlines()))
D=dict(Y)
assert len(D)==len(Y)==1347
T=[]
for i,r in enumerate(R):
    if i not in D:
        T.append(r);continue
    y=D.pop(i);A,B,E,M=model(*r)
    assert len(dict(y))==len(y)
    assert all(type(u) is int and type(v) is int and 0<=u<len(B) and (u<E or v>=0)for u,v in y)
    assert sum(v*B[u]for u,v in y)<0
    assert all(sum(v*A[u][j]for u,v in y)>=0 for j in range(M))
assert not D and len(T)==181
# Large-host moment tests.
S=1240
for J in (34,35):
    r=max(n for n in range(1,min(J,31)+1)if n*(J+1-n)<=3*(J+1))
    assert r==3
    kmax=45-J-(1 if J%2==0 else 2)
    B=F(2+kmax)-F(27,5)
    assert F(168,5)-J<0<B
    s=F(J)-F(62,5)+F(36-J,J)
    A=J*(39-J)*s-B*J*(44-J)
    derivative=2*J*s+4*B*J*(39-J)/3-S
    gap=J*s*s+4*A*B/3-S*s
    assert A>0 and derivative>0 and gap>0
    print("weight",J,"strictly positive moment gap",gap)
p0=F(118,5)
assert 36*p0*p0+F((36*3)**2,176)*p0*p0>S*p0
U=[r for r in T if r[1]<34]
print("Moment certificate leaves",len(U),"of 181 locally open modes.")
for r in U:print(*r)
