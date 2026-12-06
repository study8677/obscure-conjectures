from itertools import combinations,product
from collections import Counter
import sys

def psd(M):
 a=[row[:] for row in M];n=len(a);prev=1
 for k in range(n):
    d=a[k][k]
    if d<0:return False
    if not d:
        if any(a[k][j]for j in range(k+1,n)):return False
        continue
    for j in range(k+1,n):
        for i in range(j,n):
            q,r=divmod(a[i][j]*d-a[k][i]*a[k][j],prev);assert not r
            a[i][j]=a[j][i]=q
    prev=d
 return True

def negative_graphs(m):
    def parts(r,lo=0):
        if not r:
            yield []
            return
        for d in range(lo,2*r+1):
            c=d//2
            if c==0 or (d%2 and c<3):continue
            for t in parts(r-c,d):yield [d]+t
    for pp in parts(m,2):
        E=[];s=0
        for v in pp:
            n=v//2
            E.extend((j,j+1)for j in range(s,s+n-1))
            if v%2:E.append((s,s+n-1))
            s+=n
        yield E
    if m>=4:
        # Root at a residual-negative degree-three vertex. Its three
        # neighbors are independent and every other vertex has a unique
        # parent among those three, by the equality identity.
        for w in product(range(3),repeat=3):
            if w!=tuple(sorted(w)) or sum(w)!=m-4:continue
            E0=[(0,j)for j in range(1,4)];v=4
            for j,r in enumerate(w,1):
                E0.extend((j,k)for k in range(v,v+r));v+=r
            T=list(combinations(range(4,m),2))
            for mask in range(1<<len(T)):
                dg=[0]*m;E=E0[:]
                for i,(j,k) in enumerate(T):
                    if mask>>i&1:dg[j]+=1;dg[k]+=1;E.append((j,k))
                if max(dg)<=2:yield E

def matchings(E,a=0,seen=0):
    yield ()
    for j in range(a,len(E)):
        x,y=E[j];b=(1<<x)|(1<<y)
        if seen&b:continue
        for R in matchings(E,j+1,seen|b):yield ((min(x,y),max(x,y)),)+R

for amin,m in [(a,m)for a in (0,1)for m in range(12-a,7-a,-1) if not sys.argv[1:] or m in set(map(int,sys.argv[1:]))]:
 z=15-amin-m;mask=(1<<m)-1;mp=list(combinations(range(m),2))
 stats=Counter();op=[]
 for E in negative_graphs(m):
    C=[0]*m
    for i,j in E:C[i]|=1<<j;C[j]|=1<<i
    G=[[23 if i==j else -15 if C[i]>>j&1 else 4 for j in range(m)]for i in range(m)]
    if not psd(G):continue
    stats['negative_graphs']+=1
    # Independent full masks checked against the entire middle Gram.
    ftypes=[]
    for T in range(1<<m):
        if T.bit_count()<m-5:continue
        w=[2 if T>>j&1 else -17 for j in range(m)]
        if psd([row+[v]for row,v in zip(G,w)]+[w+[39]]):ftypes.append((T,w))
    if not ftypes:continue
    for S in matchings(E):
        D=set(S);B=C[:]
        for i,j in S:B[i]^=1<<j;B[j]^=1<<i
        A=[mask^b^(1<<i)for i,b in enumerate(B)]
        cap=[(27 if A[i]>>j&1 else 24 )-16-int((i,j)in D)-amin-(A[i]&A[j]).bit_count()for i,j in mp]
        if min(cap,default=0)<0:continue
        stats['middle_graphs']+=1
        T0=[]
        for ix,(T,w) in enumerate(ftypes):
            if any((T&A[i]).bit_count()>(10 if T>>i&1 else 7)-amin for i in range(m)):continue
            shared=[k for k,(i,j) in enumerate(mp)if T>>i&1 and T>>j&1]
            if any(cap[k]==0 for k in shared):continue
            T0.append((T,w,shared))
        used=[0]*len(mp);unused=[0]*m;F=[];L=[]
        def rec(P,start):
            k=len(L)
            if k==z:
                stats['survivors']+=1
                if len(op)<4:op.append((E,S,L[:],F[:]))
                return
            for ti in range(start,len(T0)):
                T,w,shared=T0[ti]
                if any(used[j]>=cap[j]for j in shared):continue
                miss=[i for i in range(m)if not(T>>i&1)]
                if any(unused[i]>=3 for i in miss):continue
                for adj in range(1<<k):
                    if any(((mask^T)&(mask^U)).bit_count()>int(adj>>j&1) for j,U in enumerate(L)):continue
                    F1=[D0+(int(adj>>j&1)<<k)for j,D0 in enumerate(F)]+[adj]
                    if any(k-v.bit_count()>5 for v in F1):continue
                    L1=L+[T]
                    if any((L1[i]&L1[j]).bit_count()+(F1[i]&F1[j]).bit_count()+amin>(9 if F1[i]>>j&1 else 6)for i,j in combinations(range(k+1),2)):continue
                    if any((U&A[i]).bit_count()+sum(L1[j]>>i&1 for j in range(k+1)if F1[h]>>j&1)+amin>(10 if U>>i&1 else 7)for h,U in enumerate(L1)for i in range(m)):continue
                    row=w+[1 if adj>>j&1 else -18 for j in range(k)]
                    Q=[v+[x]for v,x in zip(P,row)]+[row+[39]]
                    if not psd(Q):continue
                    stats['nodes']+=1
                    for j in shared:used[j]+=1
                    for i in miss:unused[i]+=1
                    old=F[:];F[:]=F1;L.append(T);rec(Q,ti);L.pop();F[:]=old
                    for j in shared:used[j]-=1
                    for i in miss:unused[i]-=1
        rec(G,0)
 assert not op
 print("MIDDLE",amin,z,m,stats["negative_graphs"],stats["middle_graphs"],stats["nodes"])
