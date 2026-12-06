from itertools import combinations,combinations_with_replacement
from collections import Counter

def fullgraphs(f,amin):
    edges=list(combinations(range(f),2))
    X=list(range(f));allmask=(1<<f)-1
    for state in range(1<<len(edges)):
        B=[0]*f
        for i,(j,k) in enumerate(edges):
            if state>>i&1:B[j]|=1<<k;B[k]|=1<<j
        dg=[s.bit_count()for s in B]
        if not all(d<=4 for d in dg) or dg!=sorted(dg):continue
        E=[allmask^b^(1<<i)for i,b in enumerate(B)]
        cap=[(5 if not(B[j]>>k&1)else 2)-(E[j]&E[k]).bit_count()-amin for j,k in edges]
        if min(cap,default=0)<0:continue
        # Residual positive semidefinite applied to all subset indicators.
        if any(sum((B[x]&m).bit_count() for x in X if m>>x&1)*23>
               m.bit_count()*(46+m.bit_count())for m in range(1,1<<f)):
            continue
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
                if all((T&F[j]).bit_count()+(fm[j]&U).bit_count()+amin<=(6 if T>>j&1 else 3)for j in range(f)):
                    A.append(U)
        if not A:return None
        S.append(A)
    assigned=[]
    def rec(i):
        if i==m:return assigned[:]
        for a in S[i]:
            if all((assigned[j]>>i&1)==(a>>j&1)and
                (assigned[j]&a).bit_count()+(N[j]&N[i]).bit_count()+amin<=(7 if a>>j&1 else 4)
                for j in range(i)):
                assigned.append(a)
                r=rec(i+1)
                if r is not None:return r
                assigned.pop()
        return None
    return rec(0)

def enumerate_cases():
    ans=[]
    for amin,f in [(a,f)for a in (0,1)for f in range(2-a,8)]:
     m=11-amin-f;stats=Counter();op=[]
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
                ans=middlegraphs(F,L,amin)
                if ans is not None:op.append((F[:],L[:],ans));stats['low_graph']+=1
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
     ans.append({'minimals':amin,'fulls':f,'middles':m,'full_graphs':stats['full_graph'],
                 'cross_rows':stats['cross_counts'],'low_graphs':len(op)})
    return ans
