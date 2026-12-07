"""Exact replay of temporary gauge extensions and rational dual certificates."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import base64,json,runpy,sys,zlib
root=Path(__file__).resolve().parents[1]
prev=root.parent/'2026-12-07-order-324-41-43-six-side-level-nine-excluded'
first=root.parent/'2026-12-07-order-324-41-43-six-side-first-screen'
sys.path[:0]=[str(prev/'scripts'),str(first/'scripts')]
data=runpy.run_path(str(prev/'scripts/check.py'),run_name='__six_no_nine__')
from constraints import cols,pure,plus,choices
target=[r for r in data['targets'] if r[3]>=10]
def key(T):
    s,mode,N,k,f,g,p,_=T
    return s,N,k,p,f,g
domain={key(T)for T in target}
certificate=root/'certificates'
M=json.loads((certificate/'census.json').read_text())
raw=zlib.decompress(base64.b64decode(''.join((certificate/f).read_text().strip()for f in M['parts']),validate=True))
assert sha256(raw).hexdigest()==M['sha256']
B=json.loads(raw)
# For v>=28 the arithmetic estimates are monotone or simplify to v>16.
for K in domain:
    s,N,k,p,f,g=K;v=s+6
    assert v>=28 and (2*k)%45
    for m in range(5):
        assert 1-F(2*m,v)>0
        assert F(4,v)*(4-m+F(m*m,v))<(1-F(2*m,v))**2
        assert F(v,2)-m>0 and v*(4-m)+m*m<(F(v,2)-m)**2
    assert F(8,v)<1

def check(A,b,w,n):
    assert len(w)==len(b) and all(type(z)is int for z in w) and min(w[n:])>=0
    dot=lambda a:sum(x*y for x,y in zip(w,a,strict=True))
    assert dot(b)>0 and all(dot(a)<=0 for a in A)

D={}
for K,w in json.loads((certificate/'direct.json').read_text()):
    K=tuple(K);assert K in domain and K not in D
    check(*cols(K),w,3);D[K]=w

C={};count=0
for K,v in B:
    K=tuple(K);assert K in domain and K not in D and K not in C
    room=set(choices(K))
    hits=set()
    for u,sg,w in v:
        if u is None:
            assert sg is None
            tag=None
            check(*pure(K),w,3)
        else:
            tag=F(u),sg
            assert tag in room
            check(*plus(K,*tag),w,5)
        assert tag not in hits
        hits.add(tag);count+=1
    C[K]=hits
done={K for K,hits in C.items()if hits=={None,*choices(K)}}
left=[T for T in target if key(T)not in set(D)|done]
assert len(D)==M['direct'] and count==M['branch_certificates'] and len(done)==M['fully_excluded_keys']
assert dict(Counter(str(T[3])for T in left))==M['remaining']
assert [T for T in left if T[3]==11]==M['level_eleven']
print('Direct exclusions',len(D),'fully branched exclusions',len(done),'verified branch duals',count)
print('PASS: remaining profiles',M['remaining'])
