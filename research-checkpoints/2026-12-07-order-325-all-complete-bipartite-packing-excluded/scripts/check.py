from pathlib import Path
import json
from collections import Counter
from model import profiles,model,dot
witnesses=json.loads((Path(__file__).resolve().parents[1]/'certificate.json').read_text())
keys={','.join(map(str,c)):c for c in profiles}
assert len(keys)==len(profiles)==143 and keys.keys()==witnesses.keys()
cc=Counter()
for key,c in keys.items():
    n=(len(c)-4)//2
    assert 3<=n<=7
    cc[n]+=1
    A,b,d=model(c)
    w=[0]*len(b);seen=set()
    for i,x in witnesses[key]:
        assert i not in seen and 0<=i<len(w) and type(x) is int
        seen.add(i);w[i]=x
    assert all(x>=0 for x in w[d:]) and all(dot(w,v)<=0 for v in A)
    g=dot(w,b)
    assert g>0
    print(key,len(A),g)
print('profile counts by number of non-star bases',sorted(cc.items()))
print('remaining profiles of this family',len(keys)-len(witnesses))
