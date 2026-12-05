from lattice_groups_2122 import supports
from certify_frames import det,ip
from itertools import product
from math import isqrt
def prep(line):
    G,D,V,W,Y,seen,ma=supports(line,True)
    aa=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i])
         for j in range(4)] for i in range(4)]
    NN=[tuple(ip(v,row)for row in aa) for v in V]
    C=[]
    for h in ma:
        J=[j for j,v in enumerate(Y) if v in h]
        short=[]
        for p in product(*(range(-isqrt((7*q-1)//10),isqrt((7*q-1)//10)+1)
                           for q in [G[i][i] for i in range(4)])):
            if not any(p) or next(x for x in p if x)<0:continue
            w=tuple(ip(p,row)for row in aa)
            if 10*ip(w,p)>=7*D or any(ip(p,v)%D for v in h):continue
            short.append(p)
        drop=[j for j in J if W[j] and any(abs(ip(p,NN[j]))>=2*D for p in short)]
        C.append((J,short,drop))
    return C
from pathlib import Path
from sys import argv
import json
INDICES=(1851,2620,2647,2741,4815,6634,6705)
def calc(path):
    F=Path(path).read_text().splitlines()
    result=[]
    for i in INDICES:
        G,D,V,W,Y,_,H=supports(F[i],True)
        groups=prep(F[i])
        assert len(H)==len(groups)
        entries=[]
        for J,short,drop in groups:
            high=[j for j in J if W[j]]
            assert drop==high
            entries.append(dict(covered_profiles=len(J),high=high,short_directions=short))
        # Group traversal starts with one deterministic zero subgroup; sorted JSON
        # avoids depending on a particular order of equivalent groups.
        entries.sort(key=lambda x:json.dumps(x,sort_keys=True))
        result.append(dict(index=i,determinant=D,groups=entries))
    assert min(d*(16-d) for d in range(2,15))==28
    assert 240*7==10*168
    assert (2*28)*4==224 and 6*28==168
    return result
if __name__=='__main__':
    d=calc(argv[1])
    if argv[2:]==['--emit']:print(json.dumps(d,separators=(',',':')))
    else:
        assert json.loads(json.dumps(d))==json.loads((Path(__file__).parent.parent/'certificates/short-dual.json').read_text())
        print('All high profiles excluded in all lattice groups for the final seven bases.')
