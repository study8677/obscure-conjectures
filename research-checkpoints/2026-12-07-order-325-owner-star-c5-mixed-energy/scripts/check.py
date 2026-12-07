from pathlib import Path
from fractions import Fraction as F
import json,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-owner-stars-force-c5-conflict'
S=runpy.run_path(str(prior/'scripts/check.py'),run_name='__two_star_replay__')
C=S['C'];z=json.loads((base/'certificate.json').read_text());key=z['profile']
assert key in S['B']['remaining']-{S['key']}
steps,end=C['cert'][key];assert end is None
for i,kind,n in [(30,'lo',5),(21,'lo',14),(9,'up',74)]:
    assert any((j,k,q)==(i,kind,n)for j,k,q,_ in steps)
I,T,sigs,sh,R=C['F']['layout'](key)
P=C['G']['model'].__globals__['P']
assert [(P[i][6:],n)for i,n in sh]==[(('bip',2,8),1),(('star',1,11),2),(('cp',5,0),1),(('cp',6,0),3)]
assert R==F(9,10)
data={
    30:(((0,),(2,0),(0,),(1,0,0)),F(1,3),-F(1,6)),
    21:(((0,),(1,0),(2,),(0,0,0)),F(7,12),F(5,12)),
    22:(((0,),(11,0),(2,),(0,0,0)),F(7,12),-F(5,12)),
    9:(((0,),(0,0),(0,),(2,0,0)),F(5,4),F(1,2)),
    28:(((-1,),(0,0),(0,),(2,0,0)),F(7,20),F(3,10)),
    29:(((1,),(0,0),(0,),(2,0,0)),F(7,20),-F(3,10))
}
for i,(sig,d,x) in data.items():
    q,t,_=T[I[i]]
    assert sigs[I[i]]=={sig} and 3-q==d and t[-1]==x
assert [i for i,j in enumerate(I)if any(2 in p[2]for p in sigs[j])]==z['c5_types']
assert [i for i,j in enumerate(I)if any(2 in p[3]for p in sigs[j])]==[9,28,29]
assert 3*28>z['pure_c6_upper']==74
o=F(1,3);xo=-F(1,6)
a=F(7,12);xa=F(5,12);p=F(7,20);xp=F(3,10)
assert a-F(1,36)/o==F(1,2)
assert xa-F(1,6)*xo/o==F(1,2)
assert o*p<F(1,4) and a*p<1 and F(5,4)*p<1 and F(5,4)*a<1
assert F(121,12)>R and F(25,12)>R and 14+5>16
assert xo*xo/o+F(1,2)+xa*xa/a+xp*xp/p>R
assert 2*xa*xa/(a+F(1,12))==F(25,48)
assert F(5,4)-F(1,4)/o==F(1,2)
assert min(abs(F(1,2)-x*xo/o)for x in (-F(1,2),F(1,2)))==F(1,4)
assert F(29,48)+F(1,8)+xp*xp/p>R
print(key,'two parity classes force common squared norm above 9/10')
print('Profiles remaining',len(S['B']['remaining'])-2)
