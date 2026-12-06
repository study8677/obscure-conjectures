from fractions import Fraction as F
from pathlib import Path
import json
from model import rosters,node,dot
p=Path(__file__).resolve().parents[1]/'certificates'/'weights.json'
d=json.loads(p.read_text())
cases=rosters()
assert len(cases)==7 and set(d)=={str(x) for x in cases if x!=(20,20,20)}
for ds in cases:
 if str(ds) not in d:continue
 modes,E,e,G,g,n=node(ds)
 u,entries=d[str(ds)]
 selected=dict(entries)
 assert len(selected)==len(entries) and set(selected)<=set(n)
 v=[selected.get(z,0) for z in n]
 assert len(u)==len(E) and all(type(x) is int for x in u+v) and min(v)>=0
 z=[dot(u,[r[i] for r in E])+dot(v,[r[i] for r in G]) for i in range(len(modes))]
 gap=sum(min(0,q)*x[-1] for q,x in zip(z,modes))-dot(u,e)-dot(v,g)
 assert gap>0
 print(ds,'masks',len(modes),'exact margin',gap)
assert list(range(16,29,2))==[16,18,20,22,24,26,28]
print('whole pure-two case: six of seven larger-degree rosters excluded')
print('whole roster for a separate argument: (20,20,20)')
print('other branches before the K2,18 argument: four odd stars; or K2,18 with stars of size 11 and 13')
# Equal whole roster: F<=20 by an unaffected small-axis contrast, and F>=20
# from the one-low triangle bound. Then small-port P is -4 or -3.
assert 2*((1636-26)//2-19*18//2)-34*26==384
assert 19*19+3*(26-19)+1==383
assert 20+20-4>32
assert 24*(2*28+2*(-3))<(2*22)**2
# K2,18: low-neighbor full masks and heavy masks.
assert min(i-F(i*i,20) for i in range(4,17))>3
assert 2*17>32 and 2*(17+17-18)==32>30
assert 2*((1636-28)//2-17*16//2)-34*28==384
assert 17*21+3*(28-21)+2==380<384
assert 17*22+6==380 and 2*(18-2)>2*7
print('equal whole roster: opposite grouped high pairings and mixed deficit exclude it')
print('K2,18: heavy-mask pair bound and disjoint good-port incidences exclude it')
print('remaining degree-45/46 high components: exactly four odd stars')
