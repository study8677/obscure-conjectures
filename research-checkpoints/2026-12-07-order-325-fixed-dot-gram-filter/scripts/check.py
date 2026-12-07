from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement
import runpy,json,sys

base=Path(__file__).resolve().parents[1]
parents=base.parent
prior=parents/'2026-12-07-order-325-anchored-residual-gram'
bits=parents/'2026-12-07-order-325-bit-conditioned-overlap'
sys.path.insert(0,str(prior/'scripts'))
P=runpy.run_path(str(prior/'scripts/check.py'),run_name='__anchored_replay__')
G=P['G'];g=P['g'];roots=P['roots']
from gram import search
from dot_ranges import dot_range
from dot_problem import problem,rows
lattice=P['lattice'];prop=P['prop']

def read(f):return json.loads(f.read_text())
def learned(key):
    w=read(bits/'certificates'/f'{key}.json')[0]
    f=prior/'certificates'/f'{key}.json'
    if f.exists():w+=read(f)[0]
    return w

class Override:
    def __init__(self,D,p,x):self.D=D;self.p=p;self.x=(x,)
    def __getitem__(self,q):return self.x if q==self.p else self.D[q]

from math import comb
def layout(key):
    _,_,_,T,S,sh,R=G['model'](tuple(map(int,key.split(','))))
    N=len(T);size=[];hh=[]
    for l in S:
        p=[G['signature_stats'](sh,sig)for sig in l]
        k={i for i,j in p}
        assert len(k)==1
        size.append(k.pop());hh.append(max(j for i,j in p))
    E=[-1]*N
    for i,j in combinations_with_replacement(range(N),2):
        _,z=G['bit_range'](R,sh,T[i],T[j],S[i],S[j])
        if z is not None:E[i]=max(E[i],z[1]);E[j]=max(E[j],z[1])
    I=[i for i in range(N)if size[i]<=36 and hh[i]+(36-size[i])*E[i]+comb(36-size[i],2)>=(684+size[i])//2]
    return I,T,S,sh,R

allowed=P['allowed']-P['closed']
assert len(allowed)==24
deleted=read(base/'certificates/filtered-dots.json')
assert deleted.keys()<=allowed
counts=Counter();closed_direct=set()
for key,tests in sorted(deleted.items()):
    I,T,S,sh,R=layout(key)
    state={i:b for i,b,_ in learned(key)}
    V=[i for i in range(len(I)) if state.get(i,1)]
    M={i for i,b in state.items() if b}
    assert M and M<=set(V)
    diag={i:3-T[I[i]][0]-T[I[i]][1][-1]**2/R for i in V}
    om={(i,j):dot_range(R,sh,T[I[i]],T[I[j]],S[I[i]],S[I[j]]) for i,j in combinations_with_replacement(V,2)}
    D={p:tuple(sorted({v for v,bit in A},key=lambda x:(abs(x),x))) for p,A in om.items()}
    for name,witnesses in sorted(tests.items()):
        i,j=map(int,name.split(','))
        assert i<=j and i in V and j in V
        bag=sorted([i,j,*(M-{i,j})])
        assert len(bag)>=3
        gone=set()
        for a,b,n in witnesses:
            v=F(a,b)
            assert v in D[i,j] and v not in gone
            assert search(bag,Override(D,(i,j),v),diag,cutoff=1500)==(False,n)
            gone.add(v)
        old_bits={bit for v,bit in om[i,j]}
        new_bits={bit for v,bit in om[i,j] if v not in gone}
        counts.update(dots=len(gone),bits=len(old_bits-new_bits),incompatible=int(not new_bits))
        if not new_bits and i!=j and i in M and j in M:closed_direct.add(key)
print('Certified filtered dots and bits',dict(sorted(counts.items())))
print('Direct closures',sorted(closed_direct))
def verify_profile(key,steps,ending):
    A,r,d,bad,yes,forced,K,N0,weights=problem(tuple(map(int,key.split(','))))
    A,r,_=g['scale_rows'](A,r)
    N=len(A)
    l=[0]*N;u=[1 if (i,i) in bad else 241 for i in range(N)]
    for i,bit,_ in learned(key):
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
closed=set(closed_direct)
for key,(steps,end) in sorted(certs.items()):
    n=verify_profile(key,steps,end)
    if end is not None:closed.add(key)
    print(key,'probes',len(steps),'closed',end is not None,'leaves',n)
assert closed=={'0,18,20,20,20,23,23','4,18,20,20,22,23','4,20,20,20,21,22'}
print('Newly excluded',sorted(closed),'remaining',24-len(closed))
