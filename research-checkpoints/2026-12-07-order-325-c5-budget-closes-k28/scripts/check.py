"""Replay the C5 budget exclusions using exact fractions and prior type certificates."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,sys,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-four-c6-paired-caps'
sys.path.insert(0,str(prior/'scripts'))
Q=runpy.run_path(str(prior/'scripts/check.py'),run_name='__four_c6_replay__')
from geometry import get
C=Q['C'];X=Q['X'];S=Q['S'];read=Q['read']
P=C['G']['model'].__globals__['P']
Z=read(base/'certificates/fixtures.json')
assert list(Z)==['1,18,20,22,23,23,23','1,19,20,22,22,23,23']
for key,z in Z.items():
    I,T,Sig,sh,R=C['F']['layout'](key)
    assert P[sh[0][0]][6:]==('bip',2,8)
    h,j=(next(i for i,(a,n) in enumerate(sh) if P[a][6:]==('cp',k,0)) for k in (5,6))
    assert sh[h][1:]==(1 if z['pure_min'] else 2,)
    assert sh[j][1:]==(3 if z['pure_min'] else 2,)
    hit=lambda j:[i for i,t in enumerate(I)if any(2 in x[j]for x in Sig[t])]
    assert hit(h)==sorted(z['c5']+z['zero'])
    assert hit(j)==z['c6']
    _,cfg,L,U=C['verify_counts'](key,*C['cert'][key])
    for i,(n,*_) in X['bounds'].get(key,{}).items():U[int(i)]=min(U[int(i)],n)
    for directory in (base.parent/'2026-12-07-order-325-six-sign-code-bounds',base.parent/'2026-12-07-order-325-small-base-packing-bounds'):
        f=directory/'certificates'/f'{key}.json'
        if f.exists():
            for i,k,n,_ in read(f)[0]:
                if k=='lo':L[i]=n
                else:U[i]=n
    pure,large,small=z['c6']
    assert L[pure]>=z['pure_min'] and all(U[i]==0 for i in z['zero'])
    D={}
    for i in z['c5']:
        t=I[i];q,a,_=T[t]
        for x in Sig[t]:
            assert not any(x[0]) and not any(x[j])
            assert sorted(x[h])==[0]*(sh[h][1]-1)+[2]
            s,=[u for u in range(len(sh))if u!=h and any(x[u])]
            assert sh[s][1]==1
            _,_,v=P[sh[s][0]][6:]
            k,=x[s];assert k in (1,v)
            D.setdefault(i,set()).add((s,k,v,3-q,a[-1]))
        assert len(D[i])==1
    marks=[next(iter(v))for v in D.values()]
    assert all(d*F(5,4)<1 and d*F(7,20)<1 and r for s,k,v,d,r in marks)
    for (s,k,v,d,r),(t,k2,v2,d2,r2)in product(marks,repeat=2):
        side=(1 if k==1 else -1)*(1 if k2==1 else -1)
        if s!=t:dots=[F(0)]
        elif side==1:dots=[-F(1,v+1),1-F(1,v+1)]
        else:dots=[F(1,v+1)]
        got={side*(bit-dot)for bit,dot in product((0,1),dots)if (bit-dot)**2<=d*d2}
        assert got=={F(0)if s!=t else F(1,v+1)}
    budget=F(z['c6_budget']);en=F(z['c5_energy'])
    if z['pure_min']:
        assert en==min(r*r/d for _,_,_,d,r in marks)
        assert all(x>budget for x in (F(2,5)+F(1,3),F(9,35)+F(1,5)+F(1,3),F(2,5)+F(1,2)))
        assert get(3,(0,),sg=(-1,))==F(101,115)>budget
        assert get(3,(0,0))==F(11,15)>budget
        assert 3*4<z['pure_min']
    else:
        assert all(abs(r)>=F(5,12) and d<=F(7,12) and v>=11 for _,_,v,d,r in marks)
        assert en==F(5,6)**2/(2*F(7,12)+2*F(1,12))
        assert F(1,2)>budget and F(2,5)>budget
    assert R-en==budget and budget<F(9,10)
    print(key,'excluded; C6 remaining budget',budget,flush=True)
print('PASS: both C5-containing K2,8 profiles excluded')
