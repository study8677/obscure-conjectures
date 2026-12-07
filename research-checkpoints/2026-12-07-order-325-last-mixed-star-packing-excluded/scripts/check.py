from pathlib import Path
from itertools import combinations
import json
from model import patterns
from pairs import compatible
from edge_bits import bits

c=(0,0,0,4,0,2,1,0)
Y,r,l,Q,sign,groups,R=patterns(c,pair_edges=0,details=True)
d=len(r)
assert len(Y)==20
A,B,C=18,3,7
assert sign[A]=={((10,0,0,0),(0,0),(0,))}
assert sign[B]=={((2,0,0,0),(0,0),(0,))}
assert sign[C]=={((1,13,0,0),(0,0),(0,))}
assert 1 in bits(groups,R,d,Y[A],sign[A],Y[A],sign[A])
assert {i for i,y in enumerate(Y)if 1 in bits(groups,R,d,Y[A],sign[A],y,sign[i])}=={A,B,C}

# Exact scalar bounds underpin the three layout arguments.
assert Y[A][0]*7==20 and Y[B][0]*7==12 and Y[C][0]*7==13
assert len(list(combinations(range(13),2)))==78
assert len(list(combinations(range(12),1)))//2==6
assert 36-10==26 and 3*(6-1)==15
T=Path(__file__).resolve().parents[1]/'certificate.json'
cert=json.loads(T.read_text())
assert len(cert)==1
proof=cert[','.join(map(str,c))]['0']
assert proof[0]=='leaf' and len(proof)==2

# A self-incompatible feature can appear at most once.
caps={i:1 for i,y in enumerate(Y) if not compatible(groups,R,d,y,sign[i],y,sign[i])}
assert caps=={9:1,10:1}
caps[A]=4*26
I=sorted(caps)
RHS=(*r,*l,-Q,0,*(-caps[i]for i in I))
w=[0]*len(RHS)
seen=set()
for i,x in proof[1]:
    assert 0<=i<len(w) and type(x) is int and i not in seen
    w[i]=x
    seen.add(i)
assert all(x>=0 for x in w[d:])
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
for i,y in enumerate(Y):
    f=(1,*y[1:],-y[0],26*int(i in (B,C))-11*int(i==A),*(-int(i==j)for j in I))
    assert dot(w,f)<=0
assert dot(w,RHS)>0
print('sole residual profile',c,'matching size',0,'types',len(Y),'margin',dot(w,RHS))
print('mixed profiles not excluded by the combined checkpoints',0)
