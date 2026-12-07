from collections import Counter
import hashlib,json,base64,zlib
from pathlib import Path
from model import candidates,P
from weighted_problem import problem,rows
from propagate import propagate

base=Path(__file__).resolve().parents[1]
manifest=json.loads((base/'manifest.json').read_text())
data=bytearray()
for i,digest in enumerate(manifest['chunks']):
    chunk=(base/'certificates'/f'{i:03}.txt').read_bytes()
    assert hashlib.sha256(chunk).hexdigest()==digest
    data.extend(chunk)
assert manifest["encoding"]=="base64+zlib"
raw=zlib.decompress(base64.b64decode(data,validate=True))
assert hashlib.sha256(raw).hexdigest()==manifest["sha256"]
cert=json.loads(raw)
previous=base.parent/'2026-12-07-order-325-mixed-pair-degree-triangle-exclusions'/'certificate.json'
older=base.parent/'2026-12-07-order-325-one-complete-base-with-cocktails'/'witnesses'
allowed={','.join(map(str,c)) for c in candidates() if sum(P[i][6]=='bip' for i in c)==1}
prior=set()
for p in older.glob('*.json'):
    z=json.loads(p.read_text())
    assert not prior&z.keys()
    prior.update(z)
assert len(allowed)==594 and len(prior)==553 and prior<=allowed
recent=json.loads(previous.read_text())
assert len(recent)==6 and recent.keys()<=allowed-prior
assert cert.keys()<=allowed-prior-recent.keys()
assert cert.keys()==manifest['trees'].keys()

def dot(w,v):
    return sum(x*y for x,y in zip(w,v,strict=True) if x)

for key,t in sorted(cert.items()):
    A,r,d,bad,yes,forced,K,N0,weights=problem(tuple(map(int,key.split(','))))
    N=len(A);count=Counter()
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
        elif tag=='empty':
            assert node==['empty'] and not any(u) and r[0]>0
        else:
            assert tag=='leaf'
            I,B,b=rows(A,r,l,u,yes,forced,K,weights)
            w=[0]*len(b);seen=set()
            for i,x in node[1]:
                assert type(i) is int and 0<=i<len(w) and i not in seen and type(x) is int
                w[i]=x;seen.add(i)
            assert all(x>=0 for x in w[d:])
            assert all(dot(w,a)<=0 for a in B)
            assert dot(w,b)>0
    check(t,[0]*N,[1 if (i,i) in bad else 241 for i in range(N)])
    assert count==manifest['trees'][key],(count,manifest['trees'][key])
    print(key,N0,N,len(bad),sorted(count.items()))
print('residual profiles',len(allowed-prior-recent.keys()-cert.keys()))
