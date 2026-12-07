from pathlib import Path
import json
from model import profiles,model,dot
witnesses=json.loads((Path(__file__).resolve().parents[1]/'certificate.json').read_text())
keys={','.join(map(str,c)):c for c in profiles}
assert len(profiles)==len(keys)==69 and len(witnesses)==66
assert witnesses.keys()<=keys.keys()
for key,entries in witnesses.items():
    V,b,d=model(keys[key])
    w=[0]*len(b);seen=set()
    for i,x in entries:
        assert i not in seen and 0<=i<len(w) and type(x) is int
        seen.add(i);w[i]=x
    assert all(x>=0 for x in w[d:])
    assert all(dot(w,a)<=0 for a in V)
    g=dot(w,b)
    assert g>0
    print(key,len(V),g)
previously_closed='5,9,0,0,0,3'
assert sorted(keys.keys()-witnesses.keys())==['3,9,1,0,1,3','4,8,0,0,0,4',previously_closed]
print('two unresolved overlays after the separate K5,9 proof',
      sorted(keys.keys()-witnesses.keys()-{previously_closed}))
