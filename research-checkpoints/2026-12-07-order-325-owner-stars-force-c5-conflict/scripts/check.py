from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,runpy,sys
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-small-base-packing-bounds'
sys.path.insert(0,str(prior/'scripts'))
B=runpy.run_path(str(prior/'scripts/check.py'),run_name='__packing_replay__')
C=B['C'];cert=json.loads((base/'certificate.json').read_text());key=cert['profile']
assert key in B['remaining'] and len(B['remaining'])==9
owner,u,v=(cert[k]for k in ('owner_type','positive_half_type','negative_half_type'))
assert (owner,u,v)==(29,19,20)
steps,end=C['cert'][key]
assert end is None
for t,n in [(owner,20),(u,16)]:
    assert any(i==t and kind=='lo' and m==n for i,kind,m,_ in steps)
I,T,S,sh,R=C['F']['layout'](key)
P=C['G']['model'].__globals__['P']
assert [(P[j][6:],n)for j,n in sh]==[(('bip',2,6),1),(('star',1,13),2),(('cp',5,0),1),(('cp',6,0),3)]
assert S[I[owner]]=={((0,),(2,0),(0,),(1,0,0))}
assert S[I[u]]=={((0,),(1,0),(2,),(0,0,0))}
assert S[I[v]]=={((0,),(13,0),(2,),(0,0,0))}
assert [j for j,i in enumerate(I)if any(2 in s[2]for s in S[i])]==[u,v]
assert 3-T[I[owner]][0]==F(2,7) and T[I[owner]][1][-1]==-F(1,7)
assert 3*(13//2)==18<cert['owner_minimum']==20
# Owner/owner allowed exterior dots, classified by shared owner and star.
for same_cp,same_star,overlap in product((False,True),(False,True),range(3)):
    if not same_star and overlap:continue
    proj=int(same_cp)+(overlap-F(2,7) if same_star else 0)
    E=[b-proj for b in (0,1)if abs(b-proj)<=F(2,7)]
    assert E==([F(2,7)] if same_star else [F(0)]) or not E
    if E and same_star and same_cp:assert overlap==0
assert R==F(41,42)
RR=R-2*F(1,49)/F(2,7)
assert RR==F(5,6)<1
for j,sign in ((u,1),(v,-1)):
    q,z,_=T[I[j]]
    assert 3-q==F(4,7) and z[-1]==sign*F(3,7)
    # Same-star exterior dot with the owner representative is ±1/7.
    m=1 if sign==1 else 13
    for over in range(max(0,m+2-13),min(m,2)+1):
        proj=over-F(m,7)
        assert [b-proj for b in (0,1)if (b-proj)**2<=F(8,49)]==[sign*F(1,7)]
    assert 3-q-F(1,49)/F(2,7)==F(1,2)
    assert z[-1]+sign*F(1,14)==sign*F(1,2)
# Identical-star exterior projections cancel each star dot's fractional term.
for dist,b,same_leaf in product(range(6),range(2),range(2)):
    e=F(b)-F(3-dist,2)-same_leaf
    if abs(e)<=F(1,2):
        assert e==0 if dist%2 else abs(e)==F(1,2)
assert 2*F(1,4)/F(1,2)>RR
assert F(3,2)-F(1,2)==1 and F(3-4,2)-F(1,2)==-1
assert cert['positive_minimum']==16 and cert['required_halves']==4*(9-2)==28>16
print(key,'owner minimum 20 forces two stars; C5 sign saturation prohibits type 20')
print('Profiles remaining',len(B['remaining'])-1)
