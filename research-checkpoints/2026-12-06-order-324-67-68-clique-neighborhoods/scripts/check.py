from rank_three import model,optimum
from rank_three_compat import lattice,cliques
from neighborhood import build
from two_anchor import build2
from helpers import eval_box
from pathlib import Path
import json,gzip
from collections import Counter
T=(324,67,68,12,54,70,3,35,285,168)
root=Path(__file__).resolve().parents[1]/'certificates'
data=json.loads(gzip.decompress((root/'weights.json.gz').read_bytes()))
def two(mo,z,C=None):
    sel,tests=z;seen=set()
    assert sel in ([0,1],[0,2],[1,2])
    for edge in (0,1):
        a=build2(T,mo,sel,edge)
        if a is None:continue
        if C is not None:
            E,e,G,g,L,U=a
            m=len(mo[2]);a=E,e,G,g,L,[v if j%m in C else 0 for j,v in enumerate(U)]
        u,v=tests[str(edge)];assert eval_box(a,u,v)>0
        seen.add(str(edge))
    assert seen==set(tests)
used=set();count=Counter()
for mo in model(T):
    ty,p,S,E,e,L,U=mo
    k=str((T,ty,p));tag,z=data[k];used.add(k);count[tag]+=1
    if tag=='box':
        assert len(z)==len(e) and all(type(s)is int for s in z)
        assert optimum(z,E,e,L,U)>0
    elif tag=='lattice':
        if z=='lattice':assert lattice(E,e)
        else:
            assert z=='cliques'
            assert all(lattice([[row[j] for j in C] for row in E],e) for C in cliques(T,ty,p,S,L))
    elif tag=='neighbor':
        j,u,v=z;assert j in (0,1,2)
        assert eval_box(build(T,mo,j),u,v)>0
    elif tag=='two':
        two(mo,z)
    else:
        assert tag=='clique_neighbors'
        seen=set()
        for C in cliques(T,ty,p,S,L):
            seen.add(str(C));val=z[str(C)]
            if val=='lattice':assert lattice([[row[j] for j in C] for row in E],e)
            else:two(mo,val,set(C))
        assert seen==set(z) and len(seen)==45
assert used==set(data) and len(used)==1091
print('degree 67/68:',sorted(count.items()))
print('all bases excluded, including 45 supports of the final basis')
