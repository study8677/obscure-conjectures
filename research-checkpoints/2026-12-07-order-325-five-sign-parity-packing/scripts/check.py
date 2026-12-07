from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-count-tree-extra'
S=runpy.run_path(str(prior/'scripts/check.py'),run_name='__count_tree_replay__')
C=S['C']
p=json.loads((base/'certificate.json').read_text())
key=p['profile'];i=p['type']
assert key not in S['cert'] and key not in S['S']['cert'] and key!=S['S']['t']['profile']
steps,end=C['cert'][key]
assert end is None and p['lower']==62
assert any(t==i and op=='lo' and n==p['lower'] for t,op,n,_ in steps)
I,T,sigs,sh,R=C['F']['layout'](key)
P=C['G']['model'].__globals__['P']
assert [(P[j][6:],n)for j,n in sh]==[(('bip',2,8),1),(('star',1,13),2),(('cp',5,0),3),(('cp',6,0),1)]
q,z,_=T[I[i]]
assert sigs[I[i]]=={((0,),(1,0),(2,0,0),(0,))}
assert q==F(17,7) and z[-1]==F(3,7) and R==F(92,105)
r=3-q;lo=2*z[-1]**2/R-r
assert r==F(4,7) and lo==-F(7,46)
assert F(3,2)-F(1,14)+lo>1
num=0
for cp,star,b in product((F(0),F(1),F(-1),F(0)),(F(0),-F(1,14),F(13,14)),(0,1)):
    dot=b-cp-star
    if abs(dot)<=r:assert dot==(F(0)if not star else F(1,14))
    num+=1
assert (4*z[-1])**2/(4*r+12*F(1,14))==F(72,77)>R
assert p['upper']==3*2**4==48<62
print(key,'exact lower',p['lower'],'parity packing upper',p['upper'],'arithmetic cases',num)
print('Profiles remaining',len(C['cert'])-len(S['S']['cert'])-1-len(S['cert'])-1)
