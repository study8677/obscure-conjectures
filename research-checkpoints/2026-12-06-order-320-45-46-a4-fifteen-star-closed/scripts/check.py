from roster import roster
from model import node
from model_plus import node as node_plus
from pathlib import Path
import json
from concurrent.futures import ProcessPoolExecutor
import os

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def check(job):
    i,S,W,tag,z=job
    r=(node_plus if tag=='plus' else node)(S,W)
    assert tag in ('base','plus')
    if z=='non-PSD':
        assert r is None
        return i,'non-PSD'
    else:
        assert r is not None
        modes,E,e,G,g=r
        if z=='empty':
            assert not modes and any(x>0 for x in e)
            return i,'empty'
        else:
            u,v=z
            assert len(u)==len(E) and len(v)==len(G) and all(type(x) is int for x in u+v) and min(v)>=0
            M=[dot(u,[r[j] for r in E])+dot(v,[r[j] for r in G]) for j in range(len(modes))]
            diff=sum(x[-1]*min(0,z) for x,z in zip(modes,M))-dot(u,e)-dot(v,g)
            assert diff>0
            return i,tag,len(modes),diff

def main():
    folder=Path(__file__).resolve().parents[1]/'certificates'
    rows=list(roster());assert len(rows)==421
    data={}
    for j in range(4):
        f=json.loads((folder/f'weights-{j}.json').read_text())
        assert all(k.isdigit() and int(k)%4==j for k in f)
        data.update(f)
    assert set(data)=={str(i) for i in range(len(rows))}
    jobs=[(i,S,W,*data[str(i)]) for i,(S,W) in enumerate(rows)]
    workers=int(os.environ.get('REPLAY_WORKERS','4'))
    if workers==1:
        for row in map(check,jobs):print(*row,flush=True)
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for row in pool.map(check,jobs,chunksize=1):print(*row,flush=True)
    print(len(rows),'of',len(rows),'templates excluded exactly',flush=True)
if __name__=='__main__':main()
