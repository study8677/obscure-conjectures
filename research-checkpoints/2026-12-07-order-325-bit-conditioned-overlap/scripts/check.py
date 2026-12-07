from pathlib import Path
from collections import Counter
import json,sys

base=Path(__file__).resolve().parents[1]
parents=base.parent
prev=parents/'2026-12-07-order-325-common-high-incidence-exclusion'
sys.path.append(str(prev/'scripts'))
from model import candidates,P
from weighted_problem import problem,rows
from propagate import propagate
from lattice import scale_rows,lattice

def read(p):return json.loads(p.read_text())

allowed={','.join(map(str,c)) for c in candidates() if sum(P[i][6]=='bip' for i in c)==1}
assert len(allowed)==594
p0=parents/'2026-12-07-order-325-one-complete-base-with-cocktails'/'witnesses'
earliest=set().union(*(read(f).keys() for f in p0.glob('*.json')))
for n,old in [
 (553,earliest),
 (6,read(parents/'2026-12-07-order-325-mixed-pair-degree-triangle-exclusions'/'certificate.json').keys()),
 (1,read(parents/'2026-12-07-order-325-weighted-triangle-exclusion'/'manifest.json')['trees'].keys()),
 (5,read(prev/'manifest.json')['profiles'].keys()),
 (1,{'1,19,20,20,20,21,22'})
]:
    assert len(old)==n and old<=allowed
    allowed-=old
assert len(allowed)==28

def verify(key,probes,last):
    A,r,d,bad,yes,forced,K,N0,weights=problem(tuple(map(int,key.split(','))))
    A,r,s=scale_rows(A,r)
    N=len(A)
    count=Counter()
    def visit(t,l,u):
        u=propagate(l,u,bad,yes,forced,K,weights)
        tag=t[0];count[tag]+=1
        if tag=='bounds':
            assert t==['bounds'] and any(x>y for x,y in zip(l,u,strict=True))
            return
        assert all(0<=x<=y<=241 for x,y in zip(l,u,strict=True))
        if tag in ('present','present_conflicts'):
            _,i,L,R=t
            assert type(i) is int and 0<=i<N and l[i]==0 and u[i]>0
            p=u[:];p[i]=0;visit(L,l,p)
            p=u[:];q=l[:];q[i]=1
            if tag=='present_conflicts':
                for j in range(N):
                    if j!=i and (min(i,j),max(i,j)) in bad:p[j]=0
            visit(R,q,p)
        elif tag=='integer':
            _,i,m,L,R=t
            assert type(i) is int and 0<=i<N and type(m) is int and l[i]<=m<u[i]
            p=u[:];p[i]=m;visit(L,l,p)
            q=l[:];q[i]=m+1;visit(R,q,u)
        else:
            I,B,b=rows(A,r,l,u,yes,forced,K,weights)
            if tag=='empty':
                assert t==['empty'] and not I and r[0]>0
                return
            assert I
            b,j=lattice(B,b,d,l,u,I)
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
    l=[0]*N;u=[1 if (i,i) in bad else 241 for i in range(N)]
    for i,b,t in probes:
        assert type(i) is int and 0<=i<N and l[i]==0 and u[i]>0
        assert b in (0,1)
        if b:
            p=u[:];p[i]=0;visit(t,l,p);l[i]=1
        else:
            q=l[:];q[i]=1;visit(t,q,u);u[i]=0
    if last is not None:visit(last,l,u)
    return len(probes),last is not None,dict(sorted(count.items())),[N0,N]

tests={f.stem:read(f) for f in (base/'certificates').glob('*.json')}
expected=read(base/'manifest.json')
assert tests and tests.keys()==expected.keys() and tests.keys()<=allowed
totals=Counter()
for key,arity in sorted(tests.items()):
    p,c,n,s=verify(key,*arity)
    assert [p,c,n,s]==expected[key]
    totals.update(probes=p,closed=int(c))
    totals.update(n)
    print(key,p,c,n,s)
assert Counter(b for probes,_ in tests.values() for _,b,_ in probes)=={0:310,1:55}
print('Totals',dict(sorted(totals.items())))
print('Residual profiles',len(allowed)-totals['closed'])
