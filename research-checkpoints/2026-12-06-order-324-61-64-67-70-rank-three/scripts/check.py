from rank_three import model,optimum
from rank_three_compat import lattice,cliques
from neighborhood import build
from helpers import eval_box
from pathlib import Path
import json,gzip
from collections import Counter
root=Path(__file__).resolve().parents[1]/'certificates'
data=json.loads(gzip.decompress((root/'weights.json.gz').read_bytes()))
targets=[((324,61,64,6,54,66,3,62,258,210),Counter({'box':1364,'neighbor':26})),
         ((324,67,70,3,63,72,3,85,235,192),Counter({'box':3873}))]
used=set()
for T,want in targets:
    ct=Counter()
    for mo in model(T):
        ty,v,S,E,e,L,U=mo
        key=str((T,ty,v))
        tag,z=data[key];used.add(key);ct[tag]+=1
        if tag=='box':
            assert len(z)==len(e) and all(type(s)is int for s in z)
            assert optimum(z,E,e,L,U)>0
        elif tag=='lattice':
            if z=='lattice':assert lattice(E,e)
            else:
                assert z=='cliques'
                assert all(lattice([[row[j] for j in C] for row in E],e) for C in cliques(T,ty,v,S,L))
        else:
            assert tag=='neighbor'
            j,u,v=z;assert j in (0,1,2)
            assert eval_box(build(T,mo,j),u,v)>0
    assert ct==want
    print(T,sorted(ct.items()),'all bases excluded',flush=True)
assert used==set(data)
print('two rank-three spectra excluded at order 324')
