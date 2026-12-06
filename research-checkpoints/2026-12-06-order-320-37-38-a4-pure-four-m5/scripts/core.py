from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict

def rosters():
    for ds in combinations_with_replacement((8,10,12,14,16,18,20,22),5):
        E=sum(ds);t=E//4
        if E%4 or E>72 or (E<72 and 72-E<11) or max(ds)>t:
            continue
        yield ds

def build(ds):
    m=5;t=sum(ds)//4
    omit=[i for i,d in enumerate(ds) for _ in range(t-d)]
    assert len(omit)==t
    edges=[(i,j) for i in range(m) for j,o in enumerate(omit) if i!=o]
    names=sorted({(ds[i],ds[omit[j]]) for i,j in edges})
    gi=[names.index((ds[i],ds[omit[j]])) for i,j in edges]
    K=[0]*len(names); T=[0]*len(names)
    for (i,j),g in zip(edges,gi):
        B=ds[i];k=36-B; tri=(1052-k)//2
        assert (1052-k)%2==0
        hi=(B-1)*(B-2)//2+3
        X=max((B-1)*(32-B)+3*28-(88-3*k),tri-hi-k*(k-1)//2,2*(tri-hi)-26*k)
        K[g]+=k; T[g]+=X
    cent=F(m*t,m+t)
    assert cent<8
    ov={(i,k) for i,k in combinations(range(m),2) if any(o not in (i,k) for o in omit)}
    assert all(sum((min(i,k),max(i,k)) in ov for k in range(m) if i!=k)>=3 for i in range(m))
    patterns=[]
    for x in product((0,1,2),repeat=m):
        if min(x) or any(abs(x[i]-x[k])>1 for i,k in ov):
            continue
        batches=defaultdict(list)
        for j,o in enumerate(omit):
            poss=set.intersection(*[{ -x[i],1-x[i]} for i in range(m) if i!=o])
            assert 1<=len(poss)<=2
            batches[tuple(sorted(poss))].append(j)
        fix=[0]*t; vary=[]
        for pool,js in batches.items():
            for j in js: fix[j]=pool[0]
            if len(pool)==2: vary.append((pool,js))
        x1=sum(x);x2=sum(z*z for z in x)
        y1=sum(fix);y2=sum(z*z for z in fix)
        for counts in product(*(range(len(js)+1) for pool,js in vary)):
            sy=y1+sum(k*(b-a) for k,((a,b),js) in zip(counts,vary))
            sy2=y2+sum(k*(b*b-a*a) for k,((a,b),js) in zip(counts,vary))
            loc=x2+sy2-F((x1-sy)**2,m+t)
            ip=F(t*x1+m*sy,m+t)
            norm=loc+(1-ip)**2/(8-cent)
            if norm>3:continue
            cap=248 if norm<=1 else min(248,int(2/(norm-1)))
            for inds in product(*(combinations(js,k) for k,(pool,js) in zip(counts,vary))):
                y=fix.copy()
                for ((a,b),js),js1 in zip(vary,inds):
                    for j in js1:y[j]=b
                hits=tuple(x[i]+y[j] for i,j in edges)
                if not any(hits):continue
                assert set(hits)<={0,1}
                rows=[0]*m; cols=[0]*t
                for (i,j),z in zip(edges,hits):rows[i]+=z;cols[j]+=z
                if any(rows[i]+cols[j]-2*z>(26 if z else 23) for (i,j),z in zip(edges,hits)):
                    continue
                Z=[0]*len(K); X=[0]*len(K)
                for (i,j),g,z in zip(edges,gi,hits):
                    if z:
                        Z[g]+=1;X[g]+=rows[i]+cols[j]-2
                patterns.append((hits,tuple(Z),tuple(X),cap))
    assert len({p[0] for p in patterns})==len(patterns)
    return names,K,T,[(Z,X,cap) for hits,Z,X,cap in patterns]

def gap(K,T,patterns,u,v):
    assert len(u)==len(K)==len(v) and min(v)>=0
    actual=sum(a*b for a,b in zip(v,T))-sum(a*b for a,b in zip(u,K))
    permit=0
    for Z,X,cap in patterns:
        d=sum(a*b for a,b in zip(v,X))-sum(a*b for a,b in zip(u,Z))
        permit+=cap*max(0,d)
    return actual-permit
