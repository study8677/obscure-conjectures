from rank_three import model,optimum
from rank_three_compat import lattice,cliques
from neighborhood import build
from helpers import eval_box
from pathlib import Path
import json
from collections import Counter
root=Path(__file__).resolve().parents[1]/'certificates'
data={}
for p in sorted(root.glob('weights-*.json')):
    d=json.loads(p.read_text()); assert not data.keys()&d.keys();data.update(d)
targets=[((324,23,25,4,18,27,3,120,200,60),Counter({'box':136,'neighbor':13})),
         ((324,43,46,6,36,48,3,80,240,162),Counter({'box':621,'lattice':10,'neighbor':28})),
         ((324,47,52,4,42,54,3,87,233,204),Counter({'box':671,'lattice':5,'neighbor':35}))]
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
print('three rank-three spectra excluded at order 324')
