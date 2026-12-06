from fractions import Fraction as F
from pathlib import Path
from model import parts,node
import json

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def one_class():
    w=13;k=26;C=F(8);ci=F(w,w+1);nu=ci*ci*F(22,28)
    D=ci-ci*ci/C-nu;U=3-1/C-F(18,28)
    opts=[(r,x) for r in range(1,w+1) for x in range(9,20)
          if r-F(r*r,w)+(F(r,w+1)-ci/C-ci*F(x,28))**2/D<=U]
    assert {r for r,x in opts}=={1,2,11,12,13}
    assert all(19-x>=8 for r,x in opts if r<11)
    assert 10*(w*k-130//8)>w*(w-1)*19
    print('one class: at most 16 hits from masks of size 1 or 2; masks of size at least 11 give too many coactivations')

data=json.loads((Path(__file__).resolve().parents[1]/'certificates'/'weights.json').read_text())
one_class()
used=set();C=[]
for S in parts():
    if S==(13,):continue
    key=f'38,{S}'
    u,v=data[key]
    modes,E,e,G,g=node(38,S)
    assert len(u)==len(E) and len(v)==len(G) and all(type(x) is int for x in u+v) and min(v)>=0
    M=[dot(u,[r[i] for r in E])+dot(v,[r[i] for r in G]) for i in range(len(modes))]
    diff=sum(x[-1]*min(0,z) for x,z in zip(modes,M))-dot(u,e)-dot(v,g)
    assert diff>0
    used.add(key);C.append(diff)
    print(S,'low type count',len(modes),'exact margin',diff,flush=True)
assert used==set(data) and len(used)==9
print('all ten class partitions excluded; no 13-star in degree-37/38')

from itertools import combinations_with_replacement
profiles=[p for p in combinations_with_replacement(range(15,24,2),4) if sum(p)==72]
assert len(profiles)==7
print('remaining profiles:',profiles)
