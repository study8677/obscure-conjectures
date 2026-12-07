from pathlib import Path
from collections import Counter
import json,runpy
base=Path(__file__).resolve().parents[1]
previous=base.parent/'2026-12-07-order-325-star-complement-packing'
S=runpy.run_path(str(previous/'scripts/check.py'),run_name='__packing_replay__')
C=S['C'];O=C['O']
cert={p.stem:json.loads(p.read_text())for p in (base/'certificates').glob('*.json')}
assert cert.keys()=={'1,17,19,20,20,23,23','1,18,19,20,20,22,23'}
assert cert.keys()<=C['cert'].keys()-S['cert'].keys()-{S['t']['profile']}

def check(key,tree):
    _,cfg,l,u=C['verify_counts'](key,*C['cert'][key])
    A,r,d,bad,yes,forced,K,weights,N,triples=cfg
    triples+= [tuple(Counter(t).items())for t in O['triple'].get(key,[])]
    cfg=(A,r,d,bad,yes,forced,K,weights,N,triples)
    V,M,D,G=O['dualdata'](key,O['state'])
    counts=Counter()
    def walk(t,l,u):
        u=C['propagate'](l,u,bad,yes,forced,K,weights,triples)
        tag=t[0];counts[tag]+=1
        if tag=='present':
            _,i,L,R=t
            assert type(i) is int and 0<=i<N and 0==l[i]<u[i]
            p=u[:];p[i]=0;walk(L,l,p)
            q=l[:];q[i]=1;walk(R,q,u)
        elif tag=='integer':
            _,i,n,L,R=t
            assert type(i) is int and type(n) is int and 0<=i<N and l[i]<=n<u[i]
            p=u[:];p[i]=n;walk(L,l,p)
            q=l[:];q[i]=n+1;walk(R,q,u)
        elif tag=='gram':
            _,bag,n=t
            assert all(i in V and j<=l[i] for i,j in Counter(bag).items())
            assert O['dualsearch'](bag,D,G)==(False,n)
        else:
            C['verify'](cfg,l,u,t)
    walk(tree,l,u)
    print('Excluded',key,dict(sorted(counts.items())))
    return counts
cts=Counter()
for key,tree in sorted(cert.items()):
    cts.update(check(key,tree))
assert sum(cts.values())==54 and cts['leaf']==20 and cts['residue']==7 and cts['bounds']==1
print('Totals',dict(sorted(cts.items())))
print('Profiles remaining',len(C['cert'])-len(S['cert'])-1-len(cert))
