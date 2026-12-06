from fractions import Fraction as F
from pathlib import Path
from model import parts,node
import json

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def one_class():
    w=13;k=34;C=F(20,3);ci=F(w,w+1);nu=ci*ci*F(28,36)
    D=ci-ci*ci/C-nu;U=3-1/C-F(24,36)
    opts=[r for r in range(1,w+1)
          if any(r-F(r*r,w)+(F(r,w+1)-ci/C-ci*F(x,36))**2/D<=U
                 for x in range(15,26))]
    assert opts==[11,12,13] and 12*27<10*k
    print('one class: every low hit mask has size >=11, contradicting pair coactivation average 12*27/34')

data=json.loads((Path(__file__).resolve().parents[1]/'certificates'/'weights.json').read_text())
one_class()
used=set();C=[]
for S in parts():
    if S==(13,):continue
    key=f'46,{S}'
    u,v=data[key]
    modes,E,e,G,g=node(46,S)
    assert len(u)==len(E) and len(v)==len(G) and all(type(x) is int for x in u+v) and min(v)>=0
    M=[dot(u,[r[i] for r in E])+dot(v,[r[i] for r in G]) for i in range(len(modes))]
    diff=sum(x[-1]*min(0,z) for x,z in zip(modes,M))-dot(u,e)-dot(v,g)
    assert diff>0
    used.add(key);C.append(diff)
    print(S,'low type count',len(modes),'exact margin',diff,flush=True)
assert used==set(data) and len(used)==9
print('all ten class partitions excluded; no 13-star in degree-45/46')
