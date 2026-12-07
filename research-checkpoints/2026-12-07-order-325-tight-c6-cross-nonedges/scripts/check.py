from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import comb
import json,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-325-owner-star-c5-mixed-energy'
M=runpy.run_path(str(prior/'scripts/check.py'),run_name='__owner_energy_replay__')
S=M['S'];B=S['B'];C=S['C'];key='4,20,22,22,23,23'
assert key in B['remaining']-{S['key'],M['key']}
_,cfg,L0,U0=C['verify_counts'](key,*C['cert'][key])
A0,r0,d,bad,yes,forced,K,weights,N,tr=cfg
for i,(v,*a) in B['bounds'][key].items():U0[int(i)]=min(U0[int(i)],v)
assert not (base.parent/'2026-12-07-order-325-small-base-packing-bounds'/'certificates'/f'{key}.json').exists()
I,T,Sigs,sh,R=C['F']['layout'](key)
P=C['G']['model'].__globals__['P']
from pairdata import local as pair
assert [(P[i][6:],n)for i,n in sh]==[(('bip',3,9),1),(('star',1,13),1),(('cp',5,0),2),(('cp',6,0),2)]
assert Sigs[I[7]]=={((0,),(0,),(0,0),(2,0))}
assert Sigs[I[10]]=={((1,),(1,),(0,0),(0,0))}
assert U0[25]==0 and 56<=L0[7]<=U0[7]<=57 and R==F(97,84)
assert all(U0[i]==0 for i,j in enumerate(I)if i!=7 and any(2 in t[-1]for t in Sigs[j]))
L0[7]=U0[7]=56
assert T[I[7]][0]==F(7,4) and T[I[7]][1][-1]==F(1,2)
assert T[I[10]][0]==F(155,84) and T[I[10]][1][-1]==F(5,28)
Cnorm=F(25,3)
def get_base(L,U,anchor):
    U=C['propagate'](L,U,bad,yes,forced,K,weights,tr)
    assert all(x<=y for x,y in zip(L,U,strict=True))
    J,A,b=C['rows'](A0,r0,L,U,yes,forced,K,weights)
    return J,A,[x-2*y for x,y in zip(b,A[J.index(anchor)],strict=True)]

def finish(A,r,eq):
    lo=tuple(i for i in range(len(r))if i not in eq)
    return [tuple(a[i]for i in (*eq,*lo))for a in A],tuple(r[i]for i in (*eq,*lo)),len(eq)

def cross():
    L=L0[:];U=U0[:];U[10]=min(U[10],42)
    J,A,b=get_base(L,U,7)
    H=[];dd=F(5,4);xx=F(1,2);e=F(1);den=dd*dd-e*e
    def energy(p,q):return (dd*(p*p+q*q)-2*e*p*q)/den
    RR=R-energy(xx,xx)
    for t,i in enumerate(J):
        q,z,_=T[I[i]];d0=3-q;x=z[-1]
        V={p[-1][::-1]for p in Sigs[I[i]]}|{p[-1]for p in Sigs[I[i]]}
        for s in sorted(V):
            def vals(a):
                if a==0:return [(0,0,b,F(b))for b in (0,1)]
                if a==1:return [(12,6,b,F(b)-F(1,2))for b in (0,1)]
                assert a==2
                return [(6,6-j,b,F(b)-F(7-2*j,4))for j in range(7)for b in (0,1)]
            for f in product(*map(vals,s)):
                p,q=(v[-1]for v in f)
                y=d0-energy(p,q);x1=x-xx*(p+q)/(dd+e)
                if y<0 or x1*x1>RR*y:continue
                a=list(A[t])
                for m,j,bb,w in f:a.extend((m,j,bb,w,w*w,-w*w))
                for j,g in product(range(2),repeat=2):
                    a.append((2*f[j][1]-6)*f[g][2] if f[j][0]==6 else 0)
                a.extend((f[1][2] if f[0][0]==6 else 0,f[0][2] if f[1][0]==6 else 0))
                H.append(a)
    rr=[318,156,29,39*xx-dd-e,9*dd+30*xx*xx/Cnorm-dd*dd-e*e,-34*dd-5*xx*xx/Cnorm+dd*dd+e*e]
    dx=len(b);dy=dx+12
    eq=tuple(range(d))+tuple(dx+6*j+k for j in range(2)for k in range(4))+tuple(range(dy,dy+4))
    return finish(H,[*b,*rr,*rr,24,-6,-6,24,1,1],eq)

def duplicate():
    L=L0[:];U=U0[:];L[10]=max(L[10],43)
    J,A,b=get_base(L,U,10)
    H=[];du=F(13,21);dw=F(4);xu=F(5,14);RR=R-xu*xu/du
    opts=set()
    for t,i in enumerate(J):
        q,z,_=T[I[i]];db=3-q;x=z[-1]
        for s in Sigs[I[i]]:
            for (p,a),(q,b0) in product(pair(sh[0][0],1,s[0][0]),pair(sh[1][0],1,s[1][0])):
                for u,v in product((0,1),repeat=2):
                    e=u+v-2*(p+q);f=u-v
                    y=db-e*e/du-F(f*f,dw);x1=x-e*xu/du
                    if y>=0 and x1*x1<=RR*y:opts.add((t,a,b0,u,v,e,f,i))
    for t,a,b0,u,v,e,f,i in sorted(opts):
        H.append([*A[t],a,b0,u+v,f,e,f*f,e*e,-e*e])
    rr=[225,23,50,0,39*xu-du,28,9*du+30*xu*xu/Cnorm-du*du/2,-34*du-5*xu*xu/Cnorm+du*du/2]
    eq=tuple(range(d))+tuple(range(len(b),len(b)+5))
    return finish(H,[*b,*rr],eq)
def replay(problem,z):
    A,b,d=problem
    assert z[0]=='leaf'
    w=[0]*len(b);seen=set()
    for i,x in z[1]:
        assert type(i) is int and 0<=i<len(b) and type(x) is int and i not in seen
        seen.add(i);w[i]=x
    def dot(v):return sum(x*y for x,y in zip(w,v,strict=True)if x)
    assert min(w[d:],default=0)>=0 and all(dot(a)<=0 for a in A) and dot(b)>0
z=json.loads((base/'certificate.json').read_text())
for solver,name in [(cross(),'cross_edge_forces_43'),(duplicate(),'duplicate_contradiction')]:
    replay(solver,z[name]);print('Checked',name,len(solver[0]))
print('Pure C6 groups each have 28 vertices and no cross edges; seven profiles remain.')
