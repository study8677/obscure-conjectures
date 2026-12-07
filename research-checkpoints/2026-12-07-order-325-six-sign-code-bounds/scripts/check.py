from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as F
import json,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-five-sign-parity-packing'
S=runpy.run_path(str(prior/'scripts/check.py'),run_name='__five_sign_replay__')
C=S['C'];P=S['P']
# Six-cube characters diagonalize the distance-five/six matrix.
masks=[63,*(63^(1<<i)for i in range(6))]
eigen=[sum((-1)**((x&y).bit_count())for y in masks)for x in range(64)]
assert eigen[0]==7 and min(eigen)==-5
for v in (8,10):
    q=F(1,v);d=F(1,4)+q
    observed={}
    for side,other,same,dist in product((-1,1),(-1,1),(False,True),range(7)):
        if same and side!=other:continue
        base_dot=F(int(same))-q if side==other else q
        half_dot=F(7-2*dist,4)
        vals=[b-base_dot-half_dot for b in (0,1) if abs(b-base_dot-half_dot)<=d]
        for w in vals:
            assert side*other*w == (d if side*other*(-1)**dist==1 else q-F(1,4))
        if vals:observed.setdefault((side==other,same),set()).add(dist)
    assert observed=={(True,True):{3,4,5,6},(True,False):{1,2,3,4},(False,False):{1,2,3,4}}
    for s,t in product((-1,1),repeat=2):
        for kdot in (F(1)-q,-q) if s==t else (q,):
            assert [s*t*(b-kdot) for b in (0,1) if abs(b-kdot)<=d]==[q]
    for dist in range(7):
        half_dot=F(7-2*dist,4)
        assert [b-half_dot for b in (0,1) if (b-half_dot)**2<=F(5,4)*d]==([F((-1)**dist,4)] if 1<=dist<=4 else [])
    assert F(5,4)*d<1
rows=json.loads((base/'rows.json').read_text())
C0=S['S']
remaining=set(C['cert'])-set(C0['S']['cert'])-{C0['S']['t']['profile']}-set(C0['cert'])-{S['key']}
assert len(remaining)==11 and rows.keys()<=remaining
bounds=Counter()
for key,(rr,(b,m,rtext,groups,positive)) in sorted(rows.items()):
    I,T,sg,sh,R=C['F']['layout'](key)
    assert P[sh[0][0]][6:]==('bip',2,b) and b in (6,8)
    k,=[j for j,(a,n)in enumerate(sh)if P[a][6:]==('cp',6,0)]
    assert sh[k][1]==m and str(R)==rtext
    types=[[],[],[]]
    for i,h in enumerate(I):
        hit=[x for x in sg[h]if 2 in x[k]]
        if not hit:continue
        labels=set()
        for x in hit:
            assert sorted(x[k])==[0]*(m-1)+[2] and x[0] in ((0,),(-1,),(1,))
            assert all(not any(z) for j,z in enumerate(x)if j not in (0,k))
            labels.add({0:0,-1:1,1:2}[x[0][0]])
        assert len(labels)==1 and len(hit)==len(sg[h])
        types[labels.pop()].append(i)
    assert types==groups
    pure,pl,ps=map(set,types)
    steps,end=C['cert'][key]
    assert positive==int(any(i in pure and sign=='lo' and n>0 for i,sign,n,w in steps))
    expected=[[[-int(i in pl|ps)for i in range(len(I))],-32*m]]
    alpha=F(1,2)-F(2,b+2)
    if positive and R<(b+2)*alpha*alpha+F(1,5):
        expected.extend([[[-int(i in pl)-3*int(i in ps)for i in range(len(I))],-32*m],
                         [[-int(i in pure)-2*int(i in pl)-4*int(i in ps)for i in range(len(I))],-64*m]])
    assert rr==expected
    f=base/'certificates'/f'{key}.json'
    if not f.exists():continue
    _,cfg,l,u=C['verify_counts'](key,*C['cert'][key])
    A,r,*rest=cfg
    for v,k in rr:
        A=[(*a,x)for a,x in zip(A,v,strict=True)]
        r=[*r,k]
    cfg=(A,r,*rest)
    add,last=json.loads(f.read_text())
    assert last is None
    for i,kind,n,t in add:
        if kind=='lo':
            assert l[i]<n<=u[i]
            split=u[:];split[i]=n-1;C['verify'](cfg,l,split,t);l[i]=n
        else:
            assert kind=='up' and l[i]<=n<u[i]
            split=l[:];split[i]=n+1;C['verify'](cfg,split,u,t);u[i]=n
        bounds[kind]+=1
assert bounds=={'up':18,'lo':5}
print('C6 sign-code inequalities',sum(len(x[0])for x in rows.values()),'extra count bounds',dict(bounds))
print('Profiles remaining',len(remaining))
