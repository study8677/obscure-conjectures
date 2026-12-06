from itertools import combinations,combinations_with_replacement
from collections import Counter
from fractions import Fraction as Fr

def psd(M):
 a=[list(map(Fr,r)) for r in M]; n=len(a)
 for k in range(n):
    d=a[k][k]
    if d<0:return False
    if d==0:
        if any(a[k][j] for j in range(k+1,n)):return False
        continue
    for j in range(k+1,n):
        for i in range(j,n):a[i][j]-=a[k][i]*a[k][j]/d;a[j][i]=a[i][j]
 return True

def residual(F0,N,A):
 f=len(F0);m=len(N)
 R=[[45 if i==j else 1 if F0[i]>>j&1 else -21 for j in range(f)]for i in range(f)]
 if not psd(R):return False
 X=[]
 def rec(M,k):
    if k==m:return True
    for g in range(max(X,default=-1)+2):
        if any(v==g and not (A[k]>>j&1) for j,v in enumerate(X)):continue
        w=[2 if N[k]>>j&1 else -20 for j in range(f)]
        w += [4 if A[k]>>j&1 and v!=g else -18 for j,v in enumerate(X)]
        mat=[a+[x] for a,x in zip(M,w)]+[w+[26]]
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
        if sum(degs)%2 or sum(degs)*22>nn*(44+nn):continue
        R=list(degs)
        def rec(i):
            if i==f:
                yield B[:]
                return
            avail=[j for j in range(i+1,f)if R[j]>0 and degs[i]+degs[j]>=f-3+amin]
            if len(avail)<R[i]:return
            for ns in combinations(avail,R[i]):
                for j in ns:
                    B[i]|=1<<j;B[j]|=1<<i;R[j]-=1
                if all(not (degs[j]==5 and (B[i]&B[j])) for j in ns) and (
                      degs[i]!=5 or all(not (B[j]&B[i])for j in X if B[i]>>j&1)):
                    yield from rec(i+1)
                for j in ns:
                    B[i]^=1<<j;B[j]^=1<<i;R[j]+=1
        for B0 in rec(0):
            # Equality in the nonneighbor-mean bound at degree 5 forces a clique of missed full lows.
            if any(degs[i]==5 and any(B0[j]&B0[i] for j in X if B0[i]>>j&1)for i in X):continue
            E=[allmask^b^(1<<i)for i,b in enumerate(B0)]
            cap=[(6 if E[j]>>k&1 else 3)-(E[j]&E[k]).bit_count()-amin for j,k in edges]
            if min(cap,default=0)<0:continue
            if any(sum((B0[x]&m).bit_count()for x in X if m>>x&1)*22>
                     m.bit_count()*(44+m.bit_count())for m in range(1,1<<f)):continue
            yield E,edges,cap

def middlegraphs(F,N,amin):
    f=len(F);m=len(N);allm=(1<<m)-1;allf=(1<<f)-1
    # N[i]: full neighbors of middle i.
    fm=[sum(1<<i for i,T in enumerate(N)if T>>j&1)for j in range(f)]
    S=[]
    for i,T in enumerate(N):
        A=[]
        for k in range(3):
            for V in combinations((j for j in range(m)if j!=i),k):
                U=allm^(1<<i)^sum(1<<x for x in V)
                if all((T&F[j]).bit_count()+(fm[j]&U).bit_count()+amin<=(7 if T>>j&1 else 4)for j in range(f)):
                    A.append(U)
        if not A:return ()
        S.append(A)
    assigned=[]
    def rec(i):
        if i==m:
            yield assigned[:]
            return
        for a in S[i]:
            if all((assigned[j]>>i&1)==(a>>j&1)and
                (assigned[j]&a).bit_count()+(N[j]&N[i]).bit_count()+amin<=(8 if a>>j&1 else 5)
                for j in range(i)):
                assigned.append(a)
                yield from rec(i+1)
                assigned.pop()
        return None
    return rec(0)

def enumerate_cases():
    out=[]
    for amin,f in [(a,f)for a in (0,1)for f in range(2-a,10)]:
     m=12-amin-f;stats=Counter();op=[]
     for F,edges,cap in fullgraphs(f,amin):
        stats['full_graph']+=1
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
            D.append((miss,v,sig,skip))
        mis=[0]*f;cs=[0]*len(edges);L=[];used=set()
        def rec(a):
            if len(L)==m:
                stats['cross_counts']+=1
                for ans in middlegraphs(F,L,amin):
                    stats['low_graph']+=1
                    if residual(F,L,ans):op.append((F[:],L[:],ans))
                return
            for i in range(a,len(D)):
                missing,N,U,skip=D[i]
                miss=[j for j in range(f)if missing>>j&1]
                if any(mis[j]>=4 for j in miss)or any(cs[j]>=cap[j]for j in U)or any(j in used for j in skip):continue
                for j in miss:mis[j]+=1
                for j in U:cs[j]+=1
                used.update(skip);L.append(N);rec(i+int(len(miss)>=2));L.pop();used.difference_update(skip)
                for j in miss:mis[j]-=1
                for j in U:cs[j]-=1
        rec(0)
     assert not op
     out.append({'minimals':amin,'fulls':f,'middles':m,'full_graphs':stats['full_graph'],
                 'cross_rows':stats['cross_counts'],'low_graphs':stats['low_graph'],'psd_survivors':len(op)})
    return out
