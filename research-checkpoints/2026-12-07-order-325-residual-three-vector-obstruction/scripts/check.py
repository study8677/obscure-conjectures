from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from pathlib import Path
import json,sys,subprocess,zlib,base64,hashlib
from collections import Counter
base=Path(__file__).resolve().parents[1]
previous=base.parent/"2026-12-07-order-325-bit-conditioned-overlap"
sys.path.insert(0,str(previous/"scripts"))
sys.path.append(str(base.parent/"2026-12-07-order-325-common-high-incidence-exclusion"/"scripts"))
from model import model
from pairdata import group_range,signature_stats
from bitrange import bit_range
from math import comb

def pair_dots(R,sh,t,u,ss,tt):
    q,a,_=t;p,b,_=u
    mu=a[-1]*b[-1]/R
    cap=(3-q-a[-1]**2/R)*(3-p-b[-1]**2/R)
    out=set()
    for x in ss:
        for y in tt:
            V={F(0)}
            for (i,_),s,e in zip(sh,x,y,strict=True):
                V={f+g for f in V for g,_ in group_range(i,s,e)}
            for z in V:
                for bit in (0,1):
                    w=bit-z-mu
                    if w*w<=cap:out.add(w)
    return sorted(out,key=abs)

def possible(a,b,c,xs,ys,zs):
    abc=a*b*c
    yy=[(y,b*y*y)for y in ys];zz=[(z,a*z*z)for z in zs]
    for x in xs:
        s=abc-c*x*x
        if any(s+2*x*y*z>=v+w for y,v in yy for z,w in zz):return True
    return False

def run(key):
    c=tuple(map(int,key.split(',')))
    A,r,d,T,S,sh,R=model(c)
    N=len(T)
    sizes=[];hh=[]
    for l in S:
        p=[signature_stats(sh,sig)for sig in l]; k={i for i,j in p}
        assert len(k)==1
        sizes.append(k.pop());hh.append(max(j for i,j in p))
    E=[-1]*N
    for i,j in combinations_with_replacement(range(N),2):
        _,z=bit_range(R,sh,T[i],T[j],S[i],S[j])
        if z is not None:E[i]=max(E[i],z[1]);E[j]=max(E[j],z[1])
    I=[i for i in range(N)if sizes[i]<=36 and hh[i]+(36-sizes[i])*E[i]+comb(36-sizes[i],2)>=(684+sizes[i])//2]
    w=json.loads((previous/'certificates'/f'{key}.json').read_text())[0]
    L={i:b for i,b,_ in w}
    IV=[j for i,j in enumerate(I)if L.get(i,1)]
    Ix={j:i for i,j in enumerate(I)}
    H={(i,j):pair_dots(R,sh,T[i],T[j],S[i],S[j])for i,j in combinations_with_replacement(IV,2)}
    diag={i:3-T[i][0]-T[i][1][-1]**2/R for i in IV}
    bad=[]
    tested=0
    for i,j,k in combinations_with_replacement(IV,3):
        x=H[i,j];y=H[i,k];z=H[j,k]
        if not x or not y or not z:continue
        tested+=1
        if not possible(diag[i],diag[j],diag[k],x,y,z):bad.append([Ix[q] for q in (i,j,k)])
    print(key,'types',len(IV),'tested',tested,'triplecuts',len(bad),'forced-distinct',sum(len(set(t))==3 and sum(L.get(i,0)for i in t)>=2 for t in bad),flush=True)
    for key0, inds in {
        '1,18,18,20,20,23,23': (25,37,51),
        '1,18,20,20,20,22,22': (23,27,46),
    }.items():
        if key0 != key:continue
        i,j,k=(I[a] for a in inds)
        a,b,c=(diag[a] for a in (i,j,k))
        assert a>0
        assert all((a*b-x*x)*(a*c-y*y)<(a*z-x*y)**2
                   for x,y,z in product(H[i,j],H[i,k],H[j,k]))
    return bad
manifest=json.loads((base/'manifest.json').read_text())
chunk=b''
for j,digest in enumerate(manifest['chunks']):
    s=(base/'certificates'/f'{j:03}.txt').read_bytes()
    assert hashlib.sha256(s).hexdigest()==digest
    chunk+=s
raw=zlib.decompress(base64.b64decode(chunk,validate=True))
assert hashlib.sha256(raw).hexdigest()==manifest['sha256']
cert=json.loads(raw)
prior=json.loads((previous/'manifest.json').read_text())
assert len(cert)==len(prior)==28 and cert.keys()==prior.keys()
subprocess.run([sys.executable,str(previous/'scripts/check.py')],check=True,stdout=subprocess.DEVNULL)
n=0;distinct=0;closed={}
for key,L in sorted(cert.items()):
    assert L==run(key)
    n+=len(L);distinct+=sum(len(set(t))==3 for t in L)
    M={i for i,b,_ in json.loads((previous/'certificates'/f'{key}.json').read_text())[0] if b}
    for t in L:
        if len(set(t))==3 and set(t)<=M:
            closed.setdefault(key,[]).append(t)
assert n==12406 and distinct==12035
assert closed=={'1,18,18,20,20,23,23':[[25,37,51]],'1,18,20,20,20,22,22':[[23,27,46]]}
print('exact forbidden triples',n,'distinct-type triples',distinct)
print('whole profiles excluded',closed)
print('remaining profiles',len(prior)-len(closed))
