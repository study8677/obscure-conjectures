from rank_three import model,optimum
from compat import lattice,cliques
from pathlib import Path
import json
from collections import Counter
root=Path(__file__).resolve().parents[1]/'certificates'
targets=[((324,31,32,1,27,36,3,149,171,138),Counter({'box':363})),
         ((324,49,52,6,42,54,3,78,242,162),Counter({'box':489,'lattice':21,'cliques':3}))]
for T,want in targets:
    n,l,h,*_=T
    d=json.loads((root/f'weights-{l}-{h}.json').read_text())
    tracked=set();counts=Counter()
    for ty,v,S,E,e,L,U in model(T):
        key=str((T,ty,v));z=d[key]
        tracked.add(key)
        if z=='lattice':
            assert lattice(E,e);counts['lattice']+=1
        elif z=='cliques':
            assert all(lattice([[row[j] for j in C] for row in E],e) for C in cliques(T,ty,v,S,L))
            counts['cliques']+=1
        else:
            assert len(z)==len(e) and all(type(s)is int for s in z)
            assert optimum(z,E,e,L,U)>0
            counts['box']+=1
    assert set(d)==tracked and counts==want
    print(T,sorted(counts.items()),'all bases excluded')
print('two rank-three spectra excluded at order 324')
