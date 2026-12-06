from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from collections import defaultdict

def topologies():
    perm=((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0))
    for q in range(1,5):
        R=[(i,j,q-i-j) for i in range(q+1) for j in range(q-i+1)]
        for rr in product(R,repeat=3):
            if any(sum(rr[i][j] for i in range(3))!=q for j in range(3)):
                continue
            if rr!=min(tuple(tuple(rr[i][j] for j in b) for i in a)
                       for a in perm for b in perm):
                continue
            yield q,rr

def build(shape):
    q,table=shape;m=6;t=20
    ds=(9,)*3+(11,)*3
    nh=[tuple(range(3))]*(9-2*q)+[tuple(range(3,6))]*(11-q)
    for i in range(3):
        for j in range(3):
            nh.extend([tuple(k for k in range(3) if k!=i)+(3+j,)]*table[i][j])
    assert len(nh)==20 and all(len(ns)==3 for ns in nh)
    edges=[(i,j) for j,ns in enumerate(nh) for i in ns]
    assert [sum(i==g for i,j in edges) for g in range(m)]==list(ds)
    names=edges
    gi=list(range(len(edges)))
    K=[0]*len(names); T=[0]*len(names)
    for (i,j),g in zip(edges,gi):
        B=ds[i];k=37-B; tri=(1052-k)//2
        assert (1052-k)%2==0
        hi=(B-1)*(B-2)//2+1
        X=max((B-1)*(32-B)+2*29-(88-3*k),tri-hi-k*(k-1)//2,2*(tri-hi)-26*k)
        K[g]+=k; T[g]+=X
    cent=F(m*t,m+t)
    assert cent<8
    ov={(i,k) for i,k in combinations(range(m),2) if any(i in ns and k in ns for ns in nh)}
    patterns=[]
    for x in product((0,1),repeat=m):
        if min(x) or any(abs(x[i]-x[k])>1 for i,k in ov):
            continue
        batches=defaultdict(list)
        for j,ns in enumerate(nh):
            poss=set.intersection(*[{ -x[i],1-x[i]} for i in ns])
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
