"""Reconstruct exact count systems, verify three duals and replay small geometry checks."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,sys,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-small-base-packing-bounds'
sys.path.insert(0,str(prior/'scripts'))
X=runpy.run_path(str(prior/'scripts/check.py'),run_name='__packing_replay__')
S=X['S'];C=S['C'];read=lambda f:json.loads(f.read_text())
cert=read(base/'certificates/paired-total-caps.json')
assert [v[0]for v in cert.values()]==[79,83,83]
assert cert.keys()=={'0,19,20,23,23,23,23','1,17,20,23,23,23,23','1,18,19,23,23,23,23'}
for key,(cap,w) in cert.items():
    assert key in X['remaining']
    _,cfg,L,U=C['verify_counts'](key,*C['cert'][key])
    A,r,d,bad,yes,forced,K,weights,_,tr=cfg
    rr,(b,m,rt,(pure,large,small),positive)=S['rows'][key]
    assert m==4 and positive==1 and cap<=84
    for v,k in rr:
        A=[(*a,x) for a,x in zip(A,v,strict=True)]
        r=[*r,k]
    for i,(n,*_) in X['bounds'].get(key,{}).items():U[int(i)]=min(U[int(i)],n)
    for directory in (base.parent/'2026-12-07-order-325-six-sign-code-bounds',prior):
        f=directory/'certificates'/f'{key}.json'
        if f.exists():
            for i,kind,n,_ in read(f)[0]:
                if kind=='lo':L[i]=n
                else:U[i]=n
    paired=set(large+small)
    U=C['propagate'](L,U,bad,yes,forced,K,weights,tr)
    I,B,z=C['rows'](A,r,L,U,yes,forced,K,weights)
    assert I
    if b==8:
        assert len(pure)==len(large)==1 and U[pure[0]]<112 and U[large[0]]==59
    print('matrix',key,len(z),flush=True)
    B=[(*a,int(i in paired))for a,i in zip(B,I,strict=True)]
    z=[*z,cap]
    dual=[0]*len(z);seen=set()
    for j,n in w:
        assert type(j) is int and type(n) is int and 0<=j<len(z) and j not in seen
        seen.add(j);dual[j]=n
    dot=lambda v:sum(a*b for a,b in zip(dual,v,strict=True))
    assert min(dual[d:])>=0 and all(dot(a)<=0 for a in B) and dot(z)>0
    print(key,'paired <=',cap-1,'pure >=',4*28-cap+1,'dual margin',dot(z),flush=True)

# The hypercube is transitive by xor; pin one selected word to 0.
adj=[sum(1<<b for b in range(64) if (a^b).bit_count()>=3)for a in range(64)]
best,nodes=1,0
def visit(n,rem):
    global best,nodes
    best=max(best,n);nodes+=1
    while n+rem.bit_count()>best:
        m=rem&-rem;rem^=m
        visit(n+1,rem&adj[m.bit_length()-1])
visit(1,adj[0])
assert (best,nodes)==(8,1696)
print('foreign pure neighbor bound',best,'search nodes',nodes)

# A shared foreign pure neighbor forces dot >=7/20.
lower=F(2,1)/F(5,4)-F(5,4)
assert lower==F(7,20)
for dist in range(7):
    p=F(7-2*dist,4)
    possible=[bit for bit in (0,1)if lower<=bit-p<=F(5,4)]
    assert possible==([] if dist<=2 else [1] if dist<=4 else [0])
assert 28*27//2-14==364>345

def energy(A,b):
    A=[[*row,y]for row,y in zip(A,b,strict=True)]
    n=len(A)
    for k in range(n):
        d=A[k][k];assert d>0
        A[k]=[x/d for x in A[k]]
        for i in range(n):
            if i!=k:
                t=A[i][k]
                A[i]=[x-t*y for x,y in zip(A[i],A[k],strict=True)]
    return sum(x*a[-1]for x,a in zip(b,A,strict=True))
for b in (6,8):
    q=F(1,b+2);d=F(1,4)+q;x=F(1,2)-2*q
    def en(s,t):
        s=F(s,4);t=F(t,4)
        return energy([[d,q,s,0],[q,d,0,t],[s,0,F(5,4),0],[0,t,0,F(5,4)]],[x,x,F(1,2),F(1,2)])
    out=[en(s,t) for s,t in ((1,1),(-1,1),(-1,-1),(1,0),(-1,0))]
    if b==8:
        assert out==[F(3,5),F(19,20),F(6,5),F(67,95),F(97,95)]
        assert min(out[i]for i in (1,2,4))>max(F(781,840),F(11,12),F(19,21),F(373,420))
    print('negative-parity geometry',b,*out)
print('PASS: three aggregate count caps')

from geometry import check as check_occupancy
check_occupancy()
from rigid import check as compatible
excluded=read(base/'certificates/rigid-nonowner-types.json')
assert excluded.keys()==cert.keys()-{'0,19,20,23,23,23,23'}
assert 28-8-2==18 and 4*4<18
for key,types in excluded.items():
    I,T,Sig,sh,R=C['F']['layout'](key)
    found=[]
    for i,j in enumerate(I):
        q,z,_=T[j]
        if all(not any(x[-1])for x in Sig[j]):
            if not any(compatible(R,x[0][0],3-q,z[-1])for x in Sig[j]):
                found.append(i)
    assert found==types
    print(key,'excludes',len(found),'types without C6 marks under the rigid occupancy')
assert (32-28)//2==2 and 4*(28-8-2)==72>59
print('PASS: both K2,8 four-C6 component profiles excluded; the K2,6 profile remains open')
