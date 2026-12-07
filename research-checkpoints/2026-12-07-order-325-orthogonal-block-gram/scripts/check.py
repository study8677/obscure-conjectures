from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from math import floor
import json,runpy
from blocks import dualdata,dualsearch

base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-seven-required-types'
S=runpy.run_path(str(prior/'scripts/check.py'),run_name='__seven_type_replay__')
state=S['S']
allowed=state['allowed']-state['closed']-{S['key']}
assert len(allowed)==20

def read(n):
    return json.loads((base/'certificates'/f'{n}.json').read_text())

cap=read('fullgram-results')
triple=read('multitriple-results')
fixed=read('multibits-results')
sums=read('sum-caps')

class Fix:
    def __init__(self,D,p,dom):self.D=D;self.p=p;self.dom=dom
    def __getitem__(self,k):return self.dom if k==self.p else self.D[k]

def triple_test(a,b,c,xs,ys,zs):
    usable=[i for i,x in enumerate(a) if x and b[i] and c[i]]
    if not usable:return True
    for X in xs:
        for Y in ys:
            Q=[a[i]*b[i]*c[i]-b[i]*Y[i]**2-c[i]*X[i]**2 for i in usable]
            for Z in zs:
                if all(Q[j]+2*X[i]*Y[i]*Z[i]>=a[i]*Z[i]**2 for j,i in enumerate(usable)):return True
    return False

profiles=cap.keys()|triple.keys()|fixed.keys()|sums.keys()
assert profiles<=allowed
seen=Counter()
for key in sorted(profiles):
    V,M,D,G=dualdata(key,state)
    for i,(bag,n,bound) in cap.get(key,{}).items():
        i=int(i)
        assert i in V and int(i in M)<=bound<=int(i in M)+2
        assert bag==sorted(M+[i]*(bound+1-int(i in M)))
        assert dualsearch(bag,D,G)==(False,n)
        seen['multiplicity Gram']+=1
    P={p:tuple(x for x in dom if all(z*z<=a*b for z,a,b in zip(x,G[p[0]],G[p[1]],strict=True)))for p,dom in D.items()}
    for i,j,k in triple.get(key,[]):
        assert i<=j<=k and all(x in V for x in (i,j,k))
        X,Y,Z=P[i,j],P[i,k],P[j,k]
        assert X and Y and Z
        assert not triple_test(G[i],G[j],G[k],X,Y,Z)
        seen['triple']+=1
    for name,witnesses in fixed.get(key,{}).items():
        i,j=map(int,name.split(','))
        assert i<=j and i in V and j in V
        bag=sorted([i,j,*(set(M)-{i,j})])
        assert len(bag)>=3
        for a,b,n in witnesses:
            x=F(a,b)
            T=tuple(row for row in D[i,j] if row[0]==x)
            assert T and dualsearch(bag,Fix(D,(i,j),T),G,cutoff=2200)==(False,n)
            seen['fixed-dot']+=1
    for label,(bound,k) in sums.get(key,{}).items():
        i=int(label)
        assert i in V
        z=[v[0]for v in D[i,i]];d=G[i][0]
        if not z:
            assert k is None and bound==1
        elif k is None:
            h=max(z)
            assert h<0 and bound==1+floor(d/(-h))
        else:
            assert k!=i and k in M and G[k][0]>0
            v=[q[0]for q in D[min(i,k),max(i,k)]]
            if not v:
                assert bound==0
            else:
                h=max(z)
                total=0
                for l in ([x for x in v if x<0],[x for x in v if x==0],[x for x in v if x>0]):
                    if not l:continue
                    s=min(map(abs,l))**2/G[k][0]
                    assert s>h
                    total+=floor((d-h)/(s-h))
                assert total==bound
        seen['multiplicity sum']+=1
assert seen=={'multiplicity Gram':26,'multiplicity sum':38,'triple':73,'fixed-dot':23}
print(dict(sorted(seen.items())))
print('No complete profile excluded; remaining',len(allowed))
