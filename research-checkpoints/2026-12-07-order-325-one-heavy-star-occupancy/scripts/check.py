from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,runpy,sys
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-small-base-packing-bounds'
sys.path.insert(0,str(prior/'scripts'))
S0=runpy.run_path(str(prior/'scripts/check.py'),run_name='__packing_bounds_replay__')
C0=S0['C']; key='4,19,20,20,22,22'; anchor=38
assert key in S0['remaining']
_,cfg,L0,U0=C0['verify_counts'](key,*C0['cert'][key])
A0,r0,d,bad,yes,forced,K,weights,N,tr=cfg
for i,(v,*a) in S0['bounds'][key].items():U0[int(i)]=min(U0[int(i)],v)
for i,kind,n,_ in json.loads((prior/'certificates'/f'{key}.json').read_text())[0]:
    if kind=='lo':L0[i]=n
    else:U0[i]=n
assert L0[anchor]>=1
I,T,S,sh,R=C0['F']['layout'](key)
P=C0['G']['model'].__globals__['P']
assert [(P[i][6:],n)for i,n in sh]==[(('bip',3,9),1),(('star',1,11),1),(('star',1,13),2),(('cp',5,0),2)]
assert S[I[anchor]]=={((0,),(0,),(10,0),(0,0))}
assert S[I[27]]=={((0,),(0,),(1,0),(2,0))}
assert S[I[28]]=={((0,),(0,),(13,0),(2,0))}
assert R==F(55,42) and T[I[anchor]][0]==F(20,7) and T[I[anchor]][1][-1]==F(2,7)
assert T[I[27]][0]==T[I[28]][0]==F(17,7) and T[I[27]][1][-1]==-T[I[28]][1][-1]==F(3,7)
assert R-F(4,7)==F(31,42)<F(27,35)
def build(number,case):
    L=L0[:];U=U0[:]
    if case is not None:
        k,mode,m=case
        if mode=='up':U[k]=min(U[k],m)
        else:
            assert mode=='lo'
            L[k]=max(L[k],m)
    L[anchor]=max(L[anchor],number)
    U[27]=min(U[27],0 if number==2 else 32)
    U[28]=min(U[28],0 if number==2 else 32)
    if number==1:U[anchor]=min(26,U[anchor])
    U=C0['propagate'](L,U,bad,yes,forced,K,weights,tr)
    if any(a>b for a,b in zip(L,U,strict=True)):return None
    J,A,b=C0['rows'](A0,r0,L,U,yes,forced,K,weights)
    assert anchor in J
    b=[x-number*y for x,y in zip(b,A[J.index(anchor)],strict=True)]
    opts=[]
    C=F(25,3);dd=F(1,7);xx=F(2,7)
    RR=R-number*xx*xx/dd
    for t,i in enumerate(J):
        q,z,_=T[I[i]];d0=3-q;x=z[-1]
        V={p[2][::-1]for p in S[I[i]]}|{p[2]for p in S[I[i]]}
        if i==anchor and number==1:V={(10,0)}
        for s in sorted(V):
            O=[[(m,j,b0,F(5*m,7)+b0-j)for j in range(max(0,m-3),min(m,10)+1)for b0 in (0,1)]for m in s[:number]]
            for f in product(*O):
                y=d0-sum(e*e for _,_,_,e in f)/dd
                x1=x-2*sum(e for _,_,_,e in f)
                if y>=0 and x1*x1<=RR*y:opts.append((t,f))
    B=[]
    rhs=list(b)
    aadd=[315,240,26,F(11),9*dd+30*xx*xx/C-dd*dd,-34*dd-5*xx*xx/C+dd*dd]
    dx=len(b)
    rhs.extend(aadd*number)
    eq=tuple(range(d))+tuple(dx+6*j+k for j in range(number)for k in range(4))
    lo=tuple(j for j in range(len(rhs))if j not in eq)
    for t,f in opts:
        a=list(A[t])
        for m,j,bb,e in f:a.extend((m,j,bb,e,e*e,-e*e))
        B.append(tuple(a[k]for k in (*eq,*lo)))
    return B,tuple(rhs[k]for k in (*eq,*lo)),len(eq)

def check(n,case,cert):
    A,b,d=build(n,case)
    assert cert[0]=='leaf'
    w=[0]*len(b);seen=set()
    for j,x in cert[1]:
        assert type(j) is int and 0<=j<len(b) and type(x) is int and j not in seen
        seen.add(j);w[j]=x
    def dot(v):return sum(a*x for a,x in zip(w,v,strict=True) if a)
    assert min(w[d:],default=0)>=0 and all(dot(t)<=0 for t in A) and dot(b)>0
P0=json.loads((base/'certificate.json').read_text())
for name,(case,cert) in P0.items():
    check(2 if name=='star2' else 1,case,cert)
assert {tuple(case) for case,cert in P0.values()if case is not None}=={
    (6,'up',0),(12,'lo',1),(13,'up',0),(15,'lo',1),(21,'lo',1),(32,'up',0)}
print('One occupied heavy star, seven exact dual witnesses; candidate still open.')
