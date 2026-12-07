from pathlib import Path
from collections import Counter
import json,runpy
base=Path(__file__).resolve().parents[1]
old=base.parent/'2026-12-07-order-325-residual-three-vector-obstruction'
state=runpy.run_path(str(old/'scripts/check.py'),run_name='__previous_exact_replay__')
key='4,19,22,23,23,23'
assert key in state['cert'] and key not in state['closed']
p=base.parent/'2026-12-07-order-325-bit-conditioned-overlap'
prior=runpy.run_path(str(p/'scripts/check.py'),run_name='__initial_exact_replay__')
verify=prior['verify']
g=verify.__globals__
prop=g['propagate'];original_problem=g['problem']
initial,last=json.loads((p/'certificates'/f'{key}.json').read_text())
assert last is None
l0={i for i,bit,_ in initial if bit}
u0={i for i,bit,_ in initial if not bit}
triples=[tuple(Counter(t).items())for t in state['cert'][key]]

def conditional(l,u,bad,yes,forced,K,weights):
    # Activate previously proved bounds before using the triple catalogue.
    l2=[max(v,int(i in l0)) for i,v in enumerate(l)]
    u2=[0 if i in u0 else v for i,v in enumerate(u)]
    while True:
        p=prop(l2,u2,bad,yes,forced,K,weights)
        if any(x>y for x,y in zip(l2,p,strict=True)):
            # The wrapped verifier detects contradiction relative to its own l.
            for i,(x,y) in enumerate(zip(l2,p,strict=True)):
                if x>y:p[i]=min(p[i],l[i]-1)
            return p
        for t in triples:
            miss=[(i,k)for i,k in t if l2[i]<k]
            if not miss:
                i,_=t[0];p[i]=min(p[i],l[i]-1)
                return p
            if len(miss)==1:
                i,k=miss[0];p[i]=min(p[i],k-1)
        if p==u2:return p
        u2=p

g['propagate']=conditional
tests,end=json.loads((base/'certificate.json').read_text())
assert all(i not in l0|u0 for i,_,_ in tests)
assert end is not None
# The original verifier needs the same lower bounds when assembling the
# linear rows. Insert the proved positive types as fixed lower bounds in
# its columns, including activation rows, without reusing their probes.
oldrows=g['rows']
def rows(a,r,l,u,y,f,K,w):
    l2=[max(v,int(i in l0)) for i,v in enumerate(l)]
    return oldrows(a,r,l2,u,y,f,K,w)
g['rows']=rows
# Lattice rounding must also use the already proved lower bounds.
oldlat=g['lattice']
def lattice(a,b,d,l,u,I):
    l2=[max(v,int(i in l0)) for i,v in enumerate(l)]
    return oldlat(a,b,d,l2,u,I)
g['lattice']=lattice
n,closed,counts,sizes=verify(key,tests,end)
assert n==13 and closed
print('Target',key,'rules',n,'leaves',counts,'types',sizes)
print('Remaining profiles',28-len(state['closed'])-1)
