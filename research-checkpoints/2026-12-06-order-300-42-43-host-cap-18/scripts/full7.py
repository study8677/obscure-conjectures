from itertools import combinations,combinations_with_replacement
from collections import Counter
from functools import cache
from math import lcm
from fractions import Fraction as Fr

def psd(M):
    a=[row[:] for row in M];n=len(a);prev=1
    for k in range(n):
        d=a[k][k]
        if d<0:return False
        if d==0:
            if any(a[k][j]for j in range(k+1,n)):return False
            continue
        for j in range(k+1,n):
            for i in range(j,n):
                q,r=divmod(a[i][j]*d-a[k][i]*a[k][j],prev)
                assert r==0
                a[i][j]=a[j][i]=q
        prev=d
    return True

def residual(F0,N,A):
 f=len(F0);m=len(N)
 R=[[41 if i==j else 1 if F0[i]>>j&1 else -19 for j in range(f)]for i in range(f)]
 if not psd(R):return False
 X=[]
 def rec(M,k):
    if k==m:return True
    for g in range(max(X,default=-1)+2):
        if any(v==g and not (A[k]>>j&1) for j,v in enumerate(X)):continue
        w=[2 if N[k]>>j&1 else -18 for j in range(f)]
        w += [4 if A[k]>>j&1 and v!=g else -16 for j,v in enumerate(X)]
        mat=[a+[x] for a,x in zip(M,w)]+[w+[24]]
        if psd(mat):
            X.append(g)
            yes=rec(mat,k+1)
            X.pop()
            if yes:return True
    return False
 return rec(R,0)

def fullgraphs(f,amin):
    edges=list(combinations(range(f),2));allmask=(1<<f)-1
    X=list(range(f));B=[0]*f
    # Full complement degrees are sorted; every full relabels to this order.
    for degs in combinations_with_replacement(range(6),f):
        nn=sum(x>0 for x in degs)
        if sum(degs)%2 or sum(degs)*20>nn*(40+nn):continue
        R=list(degs)
        def rec(i):
            if i==f:
                yield B[:]
                return
            avail=[j for j in range(i+1,f)if R[j]>0 and degs[i]+degs[j]>=f-5+amin]
            if len(avail)<R[i]:return
            for ns in combinations(avail,R[i]):
                for j in ns:
                    B[i]|=1<<j;B[j]|=1<<i;R[j]-=1
                yield from rec(i+1)
                for j in ns:
                    B[i]^=1<<j;B[j]^=1<<i;R[j]+=1
        for B0 in rec(0):
            E=[allmask^b^(1<<i)for i,b in enumerate(B0)]
            cap=[(8 if E[j]>>k&1 else 5)-(E[j]&E[k]).bit_count()-amin for j,k in edges]
            if min(cap,default=0)<0:continue
            if any(sum((B0[x]&m).bit_count()for x in X if m>>x&1)*20>
                     m.bit_count()*(40+m.bit_count())for m in range(1,1<<f)):continue
            yield E,edges,cap

def projector(F):
    f=len(F)
    G=[[Fr(41 if i==j else 1 if F[i]>>j&1 else -19)for j in range(f)]for i in range(f)]
    for k in range(f):
        d=G[k][k]
        if d<0 or (not d and any(G[j][k]for j in range(k+1,f))):return None
        if d:
            for j in range(k+1,f):
                for i in range(j,f):G[i][j]-=G[i][k]*G[j][k]/d;G[j][i]=G[i][j]
    def coords(mask):
        v=[Fr(2 if mask>>i&1 else -18)for i in range(f)]
        a=Fr(0)
        for k in range(f):
            d=G[k][k]
            if not d:
                if v[k]:return None
            else:
                a+=v[k]*v[k]/d
                for j in range(k+1,f):v[j]-=G[j][k]*v[k]/d
        if a>24:return None
        return tuple(v),24-a
    @cache
    def project(u,v):
        return sum(u[k]*v[k]/G[k][k]for k in range(f)if G[k][k])
    return coords,project

def middlegraphs(F,N,amin,edge_ok,pro):
    f=len(F);m=len(N);allm=(1<<m)-1;allf=(1<<f)-1
    # N[i]: full neighbors of middle i.
    fm=[sum(1<<i for i,T in enumerate(N)if T>>j&1)for j in range(f)]
    S=[]
    for i,T in enumerate(N):
        A=[]
        for k in range(3 if m>=11 else 4):
            for V in combinations((j for j in range(m)if j!=i),k):
                U=allm^(1<<i)^sum(1<<x for x in V)
                if all((T&F[j]).bit_count()+(fm[j]&U).bit_count()+amin<=(9 if T>>j&1 else 6)for j in range(f)):
                    A.append(U)
        if not A:return ()
        S.append(A)
    # Rational full-span projections are fixed by the incidence masks.
    # Clear one common denominator before the subset PSD tests.
    sc=lcm(*(v.denominator for r in pro for v in r))
    PP=[[int(v*sc)for v in p]for p in pro]
    X=[];assigned=[]
    def rec(i,G):
        if i==m:
            yield assigned[:]
            return
        for a in S[i]:
            if not all((assigned[j]>>i&1)==(a>>j&1)and
                (assigned[j]&a).bit_count()+(N[j]&N[i]).bit_count()+amin<=(10 if a>>j&1 else 7) and edge_ok[i][j][0 if a>>j&1 else 1]
                for j in range(i)):continue
            for q in range(max(X,default=-1)+2):
                if any(q==v and not(a>>j&1) for j,v in enumerate(X)):continue
                x=[(4 if a>>j&1 and q!=v else -16)*sc-PP[i][j] for j,v in enumerate(X)]
                T=[row+[u]for row,u in zip(G,x)]+[x+[24*sc-PP[i][i]]]
                if psd(T):
                    assigned.append(a);X.append(q)
                    yield from rec(i+1,T)
                    X.pop();assigned.pop()
    return rec(0,[])

for amin,f in [(0,7)]:
 m=14-amin-f;stats=Counter();op=[]
 if m>=12-amin or (amin==0 and f==3 and m==11):
    print(amin,f,m,"proved early",flush=True)
    continue
 for F,edges,cap in fullgraphs(f,amin):
    stats['full_graph']+=1
    G0=[[41 if i==j else 1 if F[i]>>j&1 else -19 for j in range(f)]for i in range(f)]
    pr=projector(F)
    if pr is None:continue
    coords,project=pr
    projections={}
    D=[]
    for miss in range(1<<f):
        k=miss.bit_count()
        if k>3:continue
        mp=[i for i in range(f)if miss>>i&1]
        skip=tuple(edges.index((j,l)) for j,l in combinations(mp,2))
        if any(not(F[j]>>l&1)for j,l in combinations(mp,2)):continue
        v=((1<<f)-1)^miss
        sig=[i for i,(j,l) in enumerate(edges)if (v>>j&1)and(v>>l&1)]
        if any(cap[i]==0 for i in sig):continue
        z=coords(v)
        if z is None:continue
        projections[v]=z
        D.append((miss,v,sig,skip))
    mis=[0]*f;cs=[0]*len(edges);L=[];used=set()
    def rec(a):
        if len(L)==m:
            stats['cross_counts']+=1
            Q=[[project(projections[a][0],projections[b][0])for b in L]for a in L]
            RR=[24-Q[i][i] for i in range(m)]
            poss=[[((4-Q[i][j])**2<=RR[i]*RR[j] or (-16-Q[i][j])**2<=RR[i]*RR[j],
                   (-16-Q[i][j])**2<=RR[i]*RR[j])for j in range(m)]for i in range(m)]
            if any(not any(poss[i][j])for i in range(m)for j in range(i)):return
            for ans in middlegraphs(F,L,amin,poss,Q):
                stats['low_graph']+=1
                op.append((F[:],L[:],ans))
            return
        for i in range(a,len(D)):
            missing,N,U,skip=D[i]
            miss=[j for j in range(f)if missing>>j&1]
            if any(mis[j]>=5 for j in miss)or any(cs[j]>=cap[j]for j in U)or any(j in used for j in skip):continue
            for j in miss:mis[j]+=1
            for j in U:cs[j]+=1
            used.update(skip);L.append(N);rec(i+int(len(miss)>=2));L.pop();used.difference_update(skip)
            for j in miss:mis[j]-=1
            for j in U:cs[j]-=1
    rec(0)
 assert not op
 print('F7',stats['full_graph'],stats['cross_counts'],stats['low_graph'])
