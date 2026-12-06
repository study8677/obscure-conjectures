from rank_three import model,optimum
from rank_three_compat import lattice,cliques
from neighborhood import build
from helpers import eval_box
from two_anchor import build2
from pathlib import Path
import json,gzip
from collections import Counter
root=Path(__file__).resolve().parents[1]/'certificates'
data=json.loads(gzip.decompress((root/'weights.json.gz').read_bytes()))
targets=[((324,44,45,6,36,48,3,71,249,270),Counter({'box':349,'lattice':1,'neighbor':41,'two_anchor':4})),
         ((324,51,52,12,38,54,3,42,278,120),Counter({'box':667,'lattice':37,'neighbor':25,'two_anchor':2})),
         ((325,60,62,3,55,65,3,75,246,312),Counter({'box':795}))]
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
        elif tag=='neighbor':
            j,u,v=z;assert j in (0,1,2)
            assert eval_box(build(T,mo,j),u,v)>0
        else:
            assert tag=='two_anchor'
            sel,tests=z
            assert sel in ([0,1],[0,2],[1,2])
            done=set()
            for edge in (0,1):
                p=build2(T,mo,sel,edge)
                if p is None:continue
                u,v=tests[str(edge)]
                assert eval_box(p,u,v)>0
                done.add(str(edge))
            assert done==set(tests)
    assert ct==want
    print(T,sorted(ct.items()),'all bases excluded',flush=True)
assert used==set(data)
print('three rank-three spectra excluded at orders 324 and 325')
