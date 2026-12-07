from pathlib import Path
from math import comb,floor
from fractions import Fraction as F
from collections import Counter
import json,runpy
from polycode import code
from signed_k28 import maximum
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-count-tree-c5-pair'
T=runpy.run_path(str(prior/'scripts/check.py'),run_name='__c5_count_replay__')
remaining=T['T']['remaining']-{T['T']['key'],T['key']}
S=runpy.run_path(str(base.parent/'2026-12-07-order-325-six-sign-code-bounds'/'scripts/check.py'),run_name='__six_sign_replay__')
C=S['C']
layout=C['F']['layout'];P=C['G']['model'].__globals__['P']
assert len(remaining)==9
assert code(8,3,3,{0,1},{1,2})[:2]==(11,567051)
assert code(8,4,2,{1,2},{2,3})[:2]==(9,12577)
assert maximum()[:2]==(10,645632)
bounds=json.loads((base/'bounds.json').read_text())
assert bounds.keys()==remaining
for key,rows in sorted(bounds.items()):
    I,T,Y,sh,R=layout(key)
    for j,(n,kind,k) in rows.items():
        j=int(j);i=I[j];q,z,_=T[i]
        if kind=='K':
            assert P[sh[0][0]][6:]==('bip',2,8) and sh[0][1]==1
            assert all(x[0]==(-k,) and all(not any(t)for t in x[1:])for x in Y[i])
            assert q==k-F(k*k,10) and z[-1]==1-F(k,5)
            if k in (3,7):assert floor(R/(F(4,25)+R/10))<=3
            assert n=={3:11,4:9,5:10,6:8,7:3,8:floor(2/(F(3,5)+F(9,25)/R))}[k]
        else:
            assert kind=='S' and k in (11,13)
            a,=[j for j,(p,m) in enumerate(sh)if P[p][6:]==('star',1,k)]
            m=sh[a][1]
            assert all(sorted(x[a])==[0]*(m-1)+[k-3] and all(not any(t)for j,t in enumerate(x)if j!=a)for x in Y[i])
            assert q==k-3-F((k-3)**2,k+1)
            d=3-q;x=z[-1]
            assert 0<d<F(1,2) and x and F((k-3)**2,k+1)-d==k-6
            assert n==min(m,floor(R*d/(x*x)))*(comb(k,2)//3)
tot=Counter()
for f in sorted((base/'certificates').glob('*,*.json')):
    key=f.stem
    assert key in remaining
    _,cfg,l,u=C['verify_counts'](key,*C['cert'][key])
    A,r,*rest=cfg
    if key in S['rows']:
        for v,k in S['rows'][key][0]:
            A=[(*a,x)for a,x in zip(A,v,strict=True)]
            r=[*r,k]
        other=base.parent/'2026-12-07-order-325-six-sign-code-bounds'/'certificates'/f.name
        if other.exists():
            for i,kind,n,_ in json.loads(other.read_text())[0]:
                if kind=='lo':l[i]=n
                else:u[i]=n
    cfg=(A,r,*rest)
    for i,(n,*v)in bounds.get(key,{}).items():u[int(i)]=min(u[int(i)],n)
    steps,last=json.loads(f.read_text())
    assert last is None
    for i,kind,n,obs in steps:
        if kind=='lo':
            assert l[i]<n<=u[i]
            p=u[:];p[i]=n-1;C['verify'](cfg,l,p,obs);l[i]=n
        else:
            assert kind=='up' and l[i]<=n<u[i]
            p=l[:];p[i]=n+1;C['verify'](cfg,p,u,obs);u[i]=n
        tot[kind,obs[0]]+=1
assert tot=={('up','leaf'):20,('up','bounds'):3,('lo','leaf'):1}
print('Pure-type caps',sum(map(len,bounds.values())),'implied count bounds',sorted(tot.items()))
print('Profiles remaining',len(remaining))
