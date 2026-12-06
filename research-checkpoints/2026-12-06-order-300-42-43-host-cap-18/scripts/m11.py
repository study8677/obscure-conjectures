from itertools import combinations,combinations_with_replacement
from collections import Counter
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
            q,r=divmod(a[i][j]*d-a[k][i]*a[k][j],prev);assert r==0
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

def middlegraphs(F,N,amin):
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
    assigned=[]
    def rec(i):
        if i==m:
            yield assigned[:]
            return
        for a in S[i]:
            if all((assigned[j]>>i&1)==(a>>j&1)and
                (assigned[j]&a).bit_count()+(N[j]&N[i]).bit_count()+amin<=(10 if a>>j&1 else 7)
                for j in range(i)):
                assigned.append(a)
                yield from rec(i+1)
                assigned.pop()
        return None
    return rec(0)

def houses(n,small=4):
    yield ()
    for x in range(small,n+1):
        for tail in houses(n-x,x): yield (x,)+tail
m=11;f=3;allm=(1<<m)-1
stats=Counter();open_rows=[]
for cycles in houses(m):
    B=[0]*m;s=0
    for c in cycles:
        for i in range(c):
            j=s+i;k=s+(i+1)%c
            B[j]|=1<<k;B[k]|=1<<j
        s+=c
    A=[allm^b^(1<<i)for i,b in enumerate(B)]
    middle=list(combinations(range(m),2))
    C=[(10 if A[j]>>k&1 else 7)-(A[j]&A[k]).bit_count()for j,k in middle]
    if min(C)<0:continue
    options=[]
    for S in range(1<<m):
        if S.bit_count()<6:continue
        if any((A[j]&S).bit_count()>(9 if S>>j&1 else 6)for j in range(m)):continue
        pairs=[i for i,(j,k) in enumerate(middle) if S>>j&1 and S>>k&1]
        if any(C[i]==0 for i in pairs):continue
        options.append((S,pairs))
    for F0,edges,cap in fullgraphs(f,0):
        count=[0]*len(middle); L=[]
        def rec(i):
            if i==f:
                stats['cross']+=1
                N=[sum(1<<k for k,v in enumerate(L)if v>>j&1)for j in range(m)]
                if any((N[j]&F0[k]).bit_count()+(L[k]&A[j]).bit_count()>(9 if N[j]>>k&1 else 6)
                       for j in range(m)for k in range(f)):return
                stats['graph']+=1
                if residual(F0,N,A):open_rows.append((cycles,F0,N,A))
                return
            for S,v in options:
                if any(count[x]>=C[x]for x in v):continue
                if any((S&T).bit_count()>cap[edges.index((j,i))] or
                       ((allm^S)&(allm^T)).bit_count()>int(bool(F0[j]>>i&1)) for j,T in enumerate(L)):continue
                L.append(S)
                for x in v:count[x]+=1
                rec(i+1)
                for x in v:count[x]-=1
                L.pop()
        rec(0)
    print('M11',len(cycles),sum(cycles),len(options),stats['cross'],stats['graph'])
assert not open_rows
