import json
from pathlib import Path
from collections import Counter
from model import candidates,model,dot,P
root=Path(__file__).resolve().parents[1]
witnesses={}
for f in sorted((root/'witnesses').glob('*.json')):
    new=json.loads(f.read_text())
    assert not witnesses.keys()&new.keys()
    witnesses.update(new)
keys={}
count=Counter()
for c in candidates():
    k=sum(P[i][6]=='bip' for i in c)
    if k!=1:continue
    keys[','.join(map(str,c))]=c
    count[k]+=1
assert count=={1:594} and len(keys)==594 and len(witnesses)==553 and witnesses.keys()<=keys.keys()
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
print('profile counts',sorted(count.items()))
print('remaining profiles of this family',len(keys)-len(witnesses))
