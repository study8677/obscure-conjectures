from pathlib import Path
from collections import Counter
import json
from model import candidates,P
from weighted_problem import problem,rows
from propagate import propagate
from lattice import scale_rows,lattice

base=Path(__file__).resolve().parents[1]
profiles={','.join(map(str,c)) for c in candidates() if sum(P[i][6]=='bip' for i in c)==1}
old=base.parent/'2026-12-07-order-325-one-complete-base-with-cocktails'/'witnesses'
first=set()
for f in old.glob('*.json'):
    w=json.loads(f.read_text())
    assert not first&w.keys()
    first.update(w)
assert len(profiles)==594 and len(first)==553 and first<=profiles
second=json.loads((base.parent/'2026-12-07-order-325-mixed-pair-degree-triangle-exclusions'/'certificate.json').read_text())
third=json.loads((base.parent/'2026-12-07-order-325-weighted-triangle-exclusion'/'manifest.json').read_text())['trees']
assert len(second)==6 and second.keys()<=profiles-first
assert len(third)==1 and third.keys()<=profiles-first-second.keys()
rest=profiles-first-second.keys()-third.keys()
assert len(rest)==34
def check_profile(key,raw):
    B,r,d,bad,yes,forced,K,N0,weights=problem(tuple(map(int,key.split(','))))
    B,r,scales=scale_rows(B,r)
    N=len(B)
    count=Counter()
    def check(node,l,u):
        u=propagate(l,u,bad,yes,forced,K,weights)
        tag=node[0];count[tag]+=1
        if tag=='bounds':
            assert node==['bounds'] and any(x>y for x,y in zip(l,u,strict=True))
            return
        assert all(0<=x<=y<=241 for x,y in zip(l,u,strict=True))
        if tag in ('present','present_conflicts'):
            _,i,L,R=node
            assert type(i) is int and 0<=i<N and l[i]==0 and u[i]>0
            p=u[:];p[i]=0;check(L,l,p)
            q=l[:];q[i]=1;p=u[:]
            if tag=='present_conflicts':
                for j in range(N):
                    if j!=i and (min(i,j),max(i,j)) in bad:p[j]=0
            check(R,q,p)
        elif tag=='integer':
            _,i,m,L,R=node
            assert type(i) is int and 0<=i<N and type(m) is int and l[i]<=m<u[i]
            p=u[:];p[i]=m;check(L,l,p)
            q=l[:];q[i]=m+1;check(R,q,u)
        else:
            I,A,b=rows(B,r,l,u,yes,forced,K,weights)
            if tag=='empty':
                assert node==['empty'] and not I and r[0]>0
                return
            assert I
            b,j=lattice(A,b,d,l,u,I)
            if tag=='residue':
                assert node==['residue',j] and b is None
                return
            assert tag=='leaf' and b is not None
            w=[0]*len(b);seen=set()
            for i,x in node[1]:
                assert type(i) is int and 0<=i<len(w) and type(x) is int and i not in seen
                w[i]=x;seen.add(i)
            def dot(v):return sum(x*y for x,y in zip(w,v,strict=True) if x)
            assert min(w[d:],default=0)>=0 and all(dot(a)<=0 for a in A) and dot(b)>0
    check(raw,[0]*N,[1 if (i,i) in bad else 241 for i in range(N)])
    print(key,N0,N,len(bad),sorted(count.items()))
    return count

counts=Counter()
cert={}
for f in (base/'certificates').glob('tree-*.json'):
    cert[f.stem[5:]]=json.loads(f.read_text())
expected=json.loads((base/'manifest.json').read_text())
assert cert.keys()==expected['profiles'].keys() and cert.keys()<=rest
for key,node in sorted(cert.items()):
    n=check_profile(key,node)
    assert n==expected['profiles'][key]
    counts.update(n)
assert counts==expected['totals']
print('totals',sorted(counts.items()))
print('residual profiles',len(rest-cert.keys()))
