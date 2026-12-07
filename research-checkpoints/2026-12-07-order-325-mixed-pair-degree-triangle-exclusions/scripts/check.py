from pathlib import Path
from collections import Counter
import json,sys
from model import candidates,P
from problem import problem,rows

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

base=Path(__file__).resolve().parents[1]
earlier=base.parent/'2026-12-07-order-325-one-complete-base-with-cocktails'/'witnesses'
previous=set()
if len(sys.argv)==2:
    previous=set(json.loads(Path(sys.argv[1]).read_text()))
else:
    for p in earlier.glob('*.json'):
        z=json.loads(p.read_text())
        assert not previous&z.keys()
        previous.update(z)
allowed={','.join(map(str,c)) for c in candidates() if sum(P[i][6]=='bip' for i in c)==1}
assert len(allowed)==594 and len(previous)==553 and previous<=allowed
cert=json.loads((base/'certificate.json').read_text())
assert len(cert)==6 and cert.keys()<=allowed-previous
total=Counter()
for key,t in sorted(cert.items()):
    A,r,d,bad,yes,forced,K,N0=problem(tuple(map(int,key.split(','))))
    N=len(A);count=Counter()
    def check(node,l,u):
        assert all(0<=x<=y<=241 for x,y in zip(l,u,strict=True))
        tag=node[0]
        count[tag]+=1
        if tag in ('present','present_conflicts'):
            _,i,L,R=node
            assert 0<=i<N and l[i]==0 and u[i]>0
            p=u[:];p[i]=0;check(L,l,p)
            q=l[:];q[i]=1;p=u[:]
            if tag=='present_conflicts':
                assert any(j!=i and u[j]>0 and (min(i,j),max(i,j))in bad for j in range(N))
                for j in range(N):
                    if j!=i and (min(i,j),max(i,j))in bad:p[j]=0
            check(R,q,p)
        elif tag=='integer':
            _,i,m,L,R=node
            assert 0<=i<N and l[i]<=m<u[i] and type(m) is int
            p=u[:];p[i]=m;check(L,l,p)
            q=l[:];q[i]=m+1;check(R,q,u)
        else:
            assert tag=='leaf'
            I,B,b=rows(A,r,l,u,yes,forced,K)
            w=[0]*len(b);seen=set()
            for i,x in node[1]:
                assert 0<=i<len(b) and i not in seen and type(x) is int
                w[i]=x;seen.add(i)
            assert all(x>=0 for x in w[d:])
            assert all(dot(w,a)<=0 for a in B)
            assert dot(w,b)>0
    check(t,[0]*N,[1 if (i,i)in bad else 241 for i in range(N)])
    total.update(count)
    print(key,N0,N,len(bad),sorted(count.items()))
assert total=={'leaf':116,'present_conflicts':47,'present':6,'integer':57}
print('residual profiles',len(allowed-previous-cert.keys()))
