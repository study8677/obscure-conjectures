from pathlib import Path
from fractions import Fraction as F
from math import comb,floor
import json,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-integer-type-count-bounds'
C=runpy.run_path(str(prior/'scripts/check.py'),run_name='__exact_count_replay__')
layout=C['F']['layout']
P=C['G']['model'].__globals__['P']
cert=json.loads((base/'certificate.json').read_text())
assert len(cert)==5 and cert.keys()<=C['cert'].keys()
for key,(i,lower,used,packing,upper) in sorted(cert.items()):
    steps,end=C['cert'][key]
    assert end is None
    # All count certificates were replayed above.
    assert any(j==i and sign=='lo' and n==lower for j,sign,n,w in steps)
    I,T,S,sh,R=layout(key)
    q,z,_=T[I[i]]
    groups=[]
    for j,(code,num) in enumerate(sh):
        role,a,b=P[code][6:]
        if (role,a,b)!=('star',1,11):continue
        if all(sorted(row[j])==[0]*(num-1)+[8] and
               all(not any(v)for k,v in enumerate(row)if k!=j)
               for row in S[I[i]]):
            groups.append((j,num))
    assert len(groups)==1
    j,num=groups[0]
    assert q==8-F(8*8,12)==F(8,3)
    assert z[j]==F(2,3) and z[-1]==F(1,3)
    d=3-q;x=z[-1]
    assert 0<d<F(1,2)
    assert F(8*8,12)-d==5
    assert 11-2*8+5==0
    assert used==min(num,floor(R*d/(x*x)))
    assert packing==comb(11,2)//comb(3,2)==18
    assert upper==used*packing<lower
    print(key,'type',i,'lower',lower,'occupied stars',used,'upper',upper)
t=json.loads((base/'supplement.json').read_text())
key=t['profile'];i=t['type'];n=t['lower']
assert key not in cert and key in C['cert']
assert any(j==i and sign=='lo' and m==n for j,sign,m,w in C['cert'][key][0])
I,T,S,sh,R=layout(key)
assert [(P[code][6:],num) for code,num in sh]==[(('bip',3,9),1),(('star',1,7),1),(('star',1,13),2),(('cp',6,0),2)]
q,z,_=T[I[i]]
assert q==F(20,7) and z[-1]==F(2,7)
assert S[I[i]]=={((0,),(0,),(10,0),(0,0))}
d=3-q;x=z[-1]
assert 0<d<F(1,2) and F(100,14)-d==7
assert 13-2*10+7==0
assert comb(13,2)//3==26<n and d*3<1
v=R-2*x*x/d
assert v==F(5,24)
halves=[]
for j,h in enumerate(I):
    Q,Z,_=T[h]
    hits=[s for s in S[h] if 2 in s[-1]]
    if not hits:continue
    halves.append(j)
    assert all(not any(s[2]) for s in hits)  # never marks either occupied star
    if j==8:
        assert Q==F(7,4) and Z[-1]==F(1,2) and hits==[((0,),(0,),(0,0),(2,0))]
    else:
        assert j==29 and Q==F(11,4) and Z[-1]==-F(1,2)
        assert Z[-1]**2>v*(3-Q)
assert halves==t['half_types']
assert F(1,2)/v-F(5,4)==F(23,20)>1
print(key,'heavy type lower',n,'single-star cap',26,'remaining common squared norm',v)
print('Profiles remaining',len(C['cert'])-len(cert)-1)
