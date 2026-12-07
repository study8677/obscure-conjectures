from pathlib import Path
from collections import Counter
import json,sys,base64,zlib,hashlib,runpy
base=Path(__file__).resolve().parents[1]
prev=base.parent/'2026-12-07-order-325-orthogonal-block-gram'
sys.path.insert(0,str(prev/'scripts'))
O=runpy.run_path(str(prev/'scripts/check.py'),run_name='__block_gram_replay__')
F=O['state'];P=F['P'];G=F['G'];g=P['g']
problem=F['problem'];rows=F['rows'];lattice=F['lattice'];prop=F['prop']
base_cap=P['roots'];ortho_cap=O['cap']
manifest=json.loads((base/'manifest.json').read_text())
z=b''
for i,h in enumerate(manifest['chunks']):
    v=(base/'certificates'/f'{i:03}.txt').read_bytes()
    assert hashlib.sha256(v).hexdigest()==h
    z+=v
raw=zlib.decompress(base64.b64decode(z,validate=True))
assert hashlib.sha256(raw).hexdigest()==manifest['sha256']
cert=json.loads(raw)
assert cert.keys()==O['allowed']

def root(key):
    A,r,d,bad,yes,forced,K,N0,weights=problem(tuple(map(int,key.split(','))))
    A,r,_=g['scale_rows'](A,r)
    N=len(A);l=[0]*N;u=[1 if (i,i) in bad else 241 for i in range(N)]
    early=F['learned'](key)
    if key in F['certs']:early+=F['certs'][key][0]
    for i,b,_ in early:
        if b:l[i]=1
        else:u[i]=0
    cap,newbad=base_cap.get(key,({},set()))
    for i,v in cap.items():u[i]=min(u[i],v)
    for i,(_,_,v) in ortho_cap.get(key,{}).items():u[int(i)]=min(u[int(i)],v)
    bad=bad|newbad
    triples=[tuple(Counter(t).items())for t in G['cert'][key]]
    return (A,r,d,bad,yes,forced,K,weights,N,triples),l,u

def propagate(l,u,bad,yes,forced,K,weights,triples):
    while True:
        p=prop(l,u,bad,yes,forced,K,weights)
        if any(x>y for x,y in zip(l,p,strict=True)):return p
        for t in triples:
            missing=[(i,k)for i,k in t if l[i]<k]
            if not missing:
                i,k=t[0];p[i]=min(p[i],k-1);return p
            if len(missing)==1:
                i,k=missing[0];p[i]=min(p[i],k-1)
        if p==u:return p
        u=p

def verify(config,l,u,tagged):
    A,r,d,bad,yes,forced,K,weights,N,triples=config
    u=propagate(l,u,bad,yes,forced,K,weights,triples)
    if tagged[0]=='bounds':
        assert tagged==['bounds'] and any(x>y for x,y in zip(l,u,strict=True))
        return
    assert all(0<=x<=y<=241 for x,y in zip(l,u,strict=True))
    I,B,b=rows(A,r,l,u,yes,forced,K,weights)
    if tagged[0]=='empty':
        assert tagged==['empty'] and not I and r[0]>0
        return
    assert I
    b,j=lattice(B,b,d,l,u,I)
    if tagged[0]=='residue':
        assert tagged==['residue',j] and b is None
        return
    assert tagged[0]=='leaf' and b is not None
    w=[0]*len(b);seen=set()
    for j,x in tagged[1]:
        assert type(j) is int and 0<=j<len(b) and type(x) is int and j not in seen
        w[j]=x;seen.add(j)
    def dot(v):return sum(x*y for x,y in zip(w,v,strict=True) if x)
    assert min(w[d:],default=0)>=0 and all(dot(a)<=0 for a in B) and dot(b)>0

def verify_counts(key,steps,end):
    config,l,u=root(key)
    ct=Counter()
    for i,kind,n,w in steps:
        assert type(i) is int and type(n) is int and 0<=i<len(l)
        if kind=='lo':
            assert l[i]<n<=u[i]
            p=u[:];p[i]=n-1;verify(config,l,p,w);l[i]=n
        else:
            assert kind=='up' and l[i]<=n<u[i]
            p=l[:];p[i]=n+1;verify(config,p,u,w);u[i]=n
        ct[kind,w[0]]+=1
    assert end is None
    return ct,config,l,u

totals=Counter()
for key,(steps,end) in sorted(cert.items()):
    n,*_=verify_counts(key,steps,end)
    totals.update(n)
    print(key,len(steps),sorted(n.items()))
assert totals=={('up','leaf'):653,('lo','leaf'):29,('up','bounds'):4}
print('Exact frequency bounds',sum(totals.values()),'remaining profiles',len(cert))
