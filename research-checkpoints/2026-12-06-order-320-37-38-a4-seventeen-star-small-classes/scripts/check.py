from model import *
from itertools import combinations,product
from pathlib import Path
import json
def rows(w,maxg):
 for S in parts(w):
    g=len(S)
    if g>maxg:continue
    pairs=list(combinations(range(g),2)); b=5 if w==17 else 2*w-29
    caps=[min((S[i]+b)//S[j],(S[j]+b)//S[i]) for i,j in pairs]
    for vals in product(*(range(c+1) for c in caps)):
        E=tuple((i,j,v) for (i,j),v in zip(pairs,vals) if v)
        slack=[s+b for s in S]
        for i,j,v in E:slack[i]-=S[j]*v;slack[j]-=S[i]*v
        if min(slack)<0 or rank(matrix(S,E))<0:continue
        yield S,E

def dot(a,b): return sum(x*y for x,y in zip(a,b))
data=json.loads((Path(__file__).resolve().parents[1]/'certificates'/'weights.json').read_text())
used=set()
for S,W in rows(17,3):
    key=str((S,W));z=data[key];used.add(key)
    r=node(S,W)
    if z=='non-PSD': assert r is None;continue
    assert r is not None
    modes,E,e,G,g=r
    if z=='empty': assert not modes and any(x>0 for x in e);continue
    u,v=z
    assert len(u)==len(E) and len(v)==len(G) and all(type(x) is int for x in u+v) and min(v)>=0
    cf=[dot(u,[x[j] for x in E])+dot(v,[x[j] for x in G]) for j in range(len(modes))]
    margin=sum(m[-1]*min(0,t) for m,t in zip(modes,cf))-dot(u,e)-dot(v,g)
    assert margin>0
    print(S,W,len(modes),margin,flush=True)
assert used==set(data) and len(used)==102
print('all 102 templates with at most three classes excluded')
