from rank_three import model,optimum
from rank_three_compat import lattice,cliques
from neighborhood import build
from two_anchor import build2
from helpers import eval_box
from supports import orbit_reps
from pathlib import Path
import json,gzip
from collections import Counter
T=(324,50,51,6,42,54,3,69,251,270)
root=Path(__file__).resolve().parents[1]/'certificates'
ordinary=json.loads(gzip.decompress((root/'basis-weights.json.gz').read_bytes()))
supports={}
for p in sorted(root.glob('support-weights-*.json.gz')):
    for k,v in json.loads(gzip.decompress(p.read_bytes())).items():
        schedules=supports.setdefault(k,{})
        assert schedules.keys().isdisjoint(v)
        schedules.update(v)
def two_exact(mo,z,C=None,cache=None):
    sel,tests=z;seen=set()
    assert sel in ([0,1],[0,2],[1,2])
    for edge in (0,1):
        key=(tuple(sel),edge)
        if cache is not None:
            if key not in cache:cache[key]=build2(T,mo,sel,edge)
            a=cache[key]
        else:a=build2(T,mo,sel,edge)
        if a is None:continue
        u,v=tests[str(edge)]
        if C is None:assert eval_box(a,u,v)>0
        else:
            E,e,G,g,L,U=a;m=len(mo[2])
            assert len(u)==len(e) and len(v)==len(g)
            assert all(type(w)is int for w in u+v) and all(w>=0 for w in v)
            assert all(j%m in C or L[j]==0 for j in range(len(L)))
            penalty=0
            for i in C:
                for j in range(i,len(L),m):
                    q=sum(w*t[j] for w,t in zip(u,E) if w)+sum(w*t[j] for w,t in zip(v,G) if w)
                    penalty+=q*(L[j] if q>=0 else U[j])
            assert penalty>sum(w*z for w,z in zip(u,e))+sum(w*z for w,z in zip(v,g))
        seen.add(str(edge))
    assert seen==set(tests)
used=set();sp=set();count=Counter()
for mo in model(T):
    ty,p,S,E,e,L,U=mo
    key=str((T,ty,p))
    if key not in ordinary:
        d=supports[key];sp.add(key);count['support bases']+=1
        cc=orbit_reps(T,mo)
        assert {str(c) for c in cc}==set(d)
        cache={}
        print(ty,p,len(cc),'orbit representatives checked',flush=True)
        for c in cc:
            z=d[str(c)]
            if z=='lattice':assert lattice([[row[j] for j in c] for row in E],e)
            else:two_exact(mo,z,c,cache)
        continue
    tag,z=ordinary[key];used.add(key);count[tag]+=1
    if tag=='box':
        assert len(z)==len(e) and all(type(s)is int for s in z)
        assert optimum(z,E,e,L,U)>0
    elif tag=='lattice':
        if z=='lattice':assert lattice(E,e)
        else:
            assert z=='cliques'
            assert all(lattice([[row[j] for j in c] for row in E],e) for c in cliques(T,ty,p,S,L))
    elif tag=='neighbor':
        j,u,v=z;assert j in (0,1,2)
        assert eval_box(build(T,mo,j),u,v)>0
    else:
        assert tag=='two';two_exact(mo,z)
assert used==set(ordinary) and sp==set(supports)
assert count=={'box':421,'lattice':44,'neighbor':93,'two':2,'support bases':2}
print('all 562 Gram bases excluded:',sorted(count.items()))
