from pathlib import Path
from collections import Counter
import runpy,json
from gram import data,search

base=Path(__file__).resolve().parents[1]
parents=base.parent
prior=parents/'2026-12-07-order-325-residual-three-vector-obstruction'
bits=parents/'2026-12-07-order-325-bit-conditioned-overlap'
extra=parents/'2026-12-07-order-325-triple-propagation-extra'
G=runpy.run_path(str(prior/'scripts/check.py'),run_name='__triple_replay__')
E=runpy.run_path(str(extra/'scripts/check.py'),run_name='__extra_replay__')

def read(f):return json.loads(f.read_text())

caps=read(base/'certificates/gram4-results.json')
pairs=read(base/'certificates/anchored-results.json')
closed_before=set(G['closed'])|{E['key']}
allowed=set(G['cert'])-closed_before
assert len(allowed)==25 and caps.keys()<=allowed and pairs.keys()<=allowed
roots={}
for key in sorted(caps.keys()|pairs.keys()):
    V,M,D,diag=data(key,bits,G['model'],G['signature_stats'],G['bit_range'],G['pair_dots'])
    upper={}
    unavailable=set()
    for t,(bag,n,cap) in sorted(caps.get(key,{}).items()):
        i=int(t)
        assert i in V and len(bag)>=4 and 0<=cap<=int(i in M)+2
        assert bag==sorted(M+[i]*(cap+1-int(i in M)))
        assert search(bag,D,diag)==(False,n)
        upper[i]=cap
    for name,(bag,n) in sorted(pairs.get(key,{}).items()):
        i,j=map(int,name.split(','))
        assert i<j and i in V and j in V and i not in M and j not in M
        assert len(bag)>=4 and bag==sorted([*M,i,j])
        assert search(bag,D,diag)==(False,n)
        unavailable.add((i,j))
    roots[key]=(upper,unavailable)
assert sum(map(len,caps.values()))==82 and sum(map(len,pairs.values()))==563
print('Anchored caps',sum(map(len,caps.values())),'pair exclusions',sum(map(len,pairs.values())))

# Independently replay the closing or structural probes with the certified bounds.
g=E['verify'].__globals__
problem=E['original_problem']
rows=E['oldrows']
lattice=E['oldlat']
prop=E['prop']

def verify_profile(key,steps,ending):
    A,r,d,bad,yes,forced,K,N0,weights=problem(tuple(map(int,key.split(','))))
    A,r,_=g['scale_rows'](A,r)
    N=len(A)
    l=[0]*N;u=[1 if (i,i) in bad else 241 for i in range(N)]
    for i,bit,_ in read(bits/'certificates'/f'{key}.json')[0]:
        if bit:l[i]=1
        else:u[i]=0
    cap,blocked=roots.get(key,({},set()))
    bad=bad|blocked
    for i,v in cap.items():u[i]=min(u[i],v)
    triples=[tuple(Counter(t).items())for t in G['cert'][key]]
    counts=Counter()

    def propagate(lo,up):
        u=up[:]
        while True:
            p=prop(lo,u,bad,yes,forced,K,weights)
            if any(a>b for a,b in zip(lo,p,strict=True)):return p
            for t in triples:
                missing=[(i,k)for i,k in t if lo[i]<k]
                if not missing:
                    i,k=t[0];p[i]=min(p[i],k-1);return p
                if len(missing)==1:
                    i,k=missing[0];p[i]=min(p[i],k-1)
            if p==u:return p
            u=p

    def check(t,lo,up):
        up=propagate(lo,up)
        tag=t[0];counts[tag]+=1
        if tag=='bounds':
            assert t==['bounds'] and any(a>b for a,b in zip(lo,up,strict=True))
            return
        assert all(0<=a<=b<=241 for a,b in zip(lo,up,strict=True))
        I,B,b=rows(A,r,lo,up,yes,forced,K,weights)
        if tag=='empty':
            assert t==['empty'] and not I and r[0]>0
            return
        assert I
        b,j=lattice(B,b,d,lo,up,I)
        if tag=='residue':
            assert t==['residue',j] and b is None
            return
        assert tag=='leaf' and b is not None
        w=[0]*len(b);seen=set()
        for j,x in t[1]:
            assert type(j) is int and 0<=j<len(b) and type(x) is int and j not in seen
            w[j]=x;seen.add(j)
        def dot(v):return sum(x*y for x,y in zip(w,v,strict=True) if x)
        assert min(w[d:],default=0)>=0 and all(dot(a)<=0 for a in B) and dot(b)>0

    for i,bit,w in steps:
        assert type(i) is int and 0<=i<N and l[i]==0 and u[i]>0 and bit in (0,1)
        if bit:
            q=u[:];q[i]=0;check(w,l,q);l[i]=1
        else:
            q=l[:];q[i]=1;check(w,q,u);u[i]=0
    if ending is not None:check(ending,l,u)
    return dict(sorted(counts.items()))

certs={f.stem:read(f) for f in (base/'certificates').glob('*,*.json')}
assert certs.keys()<=allowed
closed=set()
for key,(steps,end) in sorted(certs.items()):
    counts=verify_profile(key,steps,end)
    if end is not None:closed.add(key)
    print(key,'probes',len(steps),'closed',end is not None,'leaves',counts)
assert closed
print('Newly excluded',sorted(closed),'remaining',25-len(closed))
