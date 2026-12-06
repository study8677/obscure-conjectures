from itertools import combinations
from math import comb
from fractions import Fraction as F


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def patterns(J,L):
    u=len(J)
    small=[m for m,k in L for _ in range(k)]
    B=u+len(small)
    root=[(i,j) for j,m in enumerate(small) for i in range(u) if m>>i&1]
    assert sum(J)==len(root) and min(J)>=12 and B>=17
    adj=[sum(1<<ii for ii,(ii0,jj0) in enumerate(root) if ii!=p and (i==ii0 or j==jj0)) for p,(i,j) in enumerate(root)]
    z0=F(28*36,288)
    diag=lambda d:d*d+(1-28-36)*d+28*36-z0
    W=max(x for x in range(34) if (x-(33+34-28-36+z0))**2<=diag(33)*diag(34))
    V=max(x for x in range(34) if (x-z0)**2<=diag(33)*diag(34))
    E=int(diag(34)+2*34-28-36+z0); N=int(diag(34)+z0)
    cap=max(int(diag(33)+2*33-28-36+z0),int(diag(33)+z0))
    T0=405
    assert (W,E,N,cap)==(22,26,22,20)
    arr=[[p for p,(i,j) in enumerate(root) if j==s] for s in range(len(small))]
    vals={}
    for q in range(1<<u):
        w=q.bit_count()
        elig=[j for j,m in enumerate(small) if q&m in (0,m)]
        for t in range(4-w):
            for ch in combinations(elig,t):
                s=w
                mask=sum(1<<l for l,(i,j) in enumerate(root) if q>>i&1)
                for j in ch:
                    if q&small[j]:
                        s+=1
                        for l in arr[j]:mask^=1<<l
                    else:
                        s-=1
                        for l in arr[j]:mask^=1<<l
                qB=(w+t)*B-s*s
                if not mask or 2*abs(s)>B or qB>3*B:continue
                if any((a&mask).bit_count()>(W if mask>>l&1 else V) for l,a in enumerate(adj)):continue
                if mask in vals:assert vals[mask][0]==qB
                vals[mask]=(qB,tuple(0 if j not in ch else (-1 if q&small[j] else 1) for j in range(len(small))),q)
    return small,root,adj,(W,V,E,N,cap,T0),B,vals

def system(J,L,active=None):
    small,root,adj,(W,V,E,N,cap,T0),B,vals=patterns(J,L)
    ms=sorted(vals); R=len(root); M=len(ms)
    k=[34-a.bit_count() for a in adj]
    A=[]; b=[]
    def push(builder, bound):
        A.append(builder() if active is None or len(b) in active else None)
        b.append(bound)
    for i in range(R):
        push(lambda:[x>>i&1 for x in ms],k[i])
    for p,(i,j) in enumerate(root):
        T_H=comb(J[i]-1,2)+comb(small[j].bit_count()-1,2)
        push(lambda:[-(adj[p]&x).bit_count() if x>>p&1 else 0 for x in ms],
             int(-(2*(T0-T_H)-(1+W)*k[p])))
    unique=[(j,min(1 if x.bit_count()>cap else 180,(2*B)//(vals[x][0]-B) if vals[x][0]>B else 180))for j,x in enumerate(ms)]
    bounds={}
    for j,t in unique:
        bounds[t]=bounds.get(t,0) | (1<<j)
        if t<180:push(lambda:[int(j==i) for i in range(M)],t)
    supports=[sum(1<<p for p,x in enumerate(ms)if x>>i&1) for i in range(R)]
    for i,j in combinations(range(R),2):
        bits=supports[i]&supports[j]
        limit=(E if adj[i]>>j&1 else N)-(adj[i]&adj[j]).bit_count()
        if sum(t*(bits&L).bit_count() for t,L in bounds.items())>limit:
            push(lambda:[bits>>p&1 for p in range(M)],limit)
    v=len(small)
    push(lambda:[sum(vals[x][1])**2-v*sum(z*z for z in vals[x][1])for x in ms],
         -(v-1)*(8*v-sum(m.bit_count()for m in small)))
    for i,j in combinations(range(v),2):
        push(lambda:[-(vals[x][1][i]-vals[x][1][j])**2 for x in ms],
             -16+small[i].bit_count()+small[j].bit_count())
    push(lambda:[1]*M,180)
    return A,b,R,M
