from model import node
from pathlib import Path
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
d=json.loads((Path(__file__).resolve().parents[1]/'certificates'/'weights.json').read_text())
used=set()
for w in (17,19,21,23):
    live=[]; n=0
    for s in range(1,w+1):
        for t in range(s+2*w-28):
            key=str((w,s,t))
            if key not in d: live.append((s,t));continue
            z=d[key];m,U,e=node(w,s,t)
            if z=='empty':assert not m
            else:
                assert len(z)==5 and all(type(v)is int for v in z) and min(z[3:])>=0
                margin=sum(c*min(0,dot(x,z)) for (_,_,c),x in zip(m,U))-dot(e,z)
                assert margin>0
            used.add(key);n+=1
    assert live and max(s for s,t in live)==11
    print('star size',w,'excluded',n,'remaining',len(live),'class size at most',max(s for s,t in live))
    caps={s:max(t for k,t in live if k==s) for s in sorted({k for k,t in live})}
    print('per-class upper deficit bounds:', sorted(caps.items()))
assert used==set(d) and len(used)==1182
