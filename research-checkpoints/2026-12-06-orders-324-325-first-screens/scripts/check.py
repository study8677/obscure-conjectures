from model import rows,model
from pathlib import Path
import json
from collections import defaultdict
def dot(a,b):return sum(x*y for x,y in zip(a,b))
p=Path(__file__).resolve().parents[1]/'certificates'
data={}
for n in (324,325):data.update(json.loads((p/f'rank_two_weights_{n}.json').read_text()))
used=set();stats=defaultdict(lambda:[0,0,0])
for t in rows(p/'rank_one.txt'):
    closed=open_=0
    for P,S,E,e,lo,up,_ in model(*t):
        key=str((t,P))
        if key not in data:open_+=1;continue
        u=data[key];used.add(key)
        assert len(u)==len(e) and all(type(x)is int for x in u)
        cf=[sum(v*a[i] for v,a in zip(u,E)) for i in range(len(S))]
        assert sum((lo[i] if q>=0 else up[i])*q for i,q in enumerate(cf))-dot(u,e)>0
        closed+=1
    s=stats[t[0]];s[0]+=not open_;s[1]+=closed;s[2]+=open_
    print(t,'closed bases',closed,'unexcluded bases',open_)
assert used==set(data)
assert dict(stats)=={324:[15,875,45],325:[4,223,6]}
for n,(rows_,closed,open_) in stats.items():
    print(n,'rank-two spectra fully excluded',rows_,'verified bases',closed,'unexcluded bases',open_)
print('remaining spectral rows: 324 has 42, 325 has 6')
