from pathlib import Path
import json
from model import profiles,model,dot
witnesses=json.loads((Path(__file__).resolve().parents[1]/'certificate.json').read_text())
keys={','.join(map(str,c)):c for c in profiles}
assert len(keys)==len(profiles)==155 and len(witnesses)==154 and witnesses.keys()<=keys.keys()
for key,entries in witnesses.items():
    A,b,d=model(keys[key])
    w=[0]*len(b);seen=set()
    for i,x in entries:
        assert i not in seen and 0<=i<len(w) and type(x) is int
        seen.add(i);w[i]=x
    assert all(x>=0 for x in w[d:]) and all(dot(w,v)<=0 for v in A)
    g=dot(w,b)
    assert g>0
    print(key,len(A),g)
assert keys.keys()-witnesses.keys()=={'2,8,2,8,0,0,0,4'}
print('unique residual overlay',sorted(keys.keys()-witnesses.keys()))
