from fractions import Fraction as F
from itertools import combinations_with_replacement, product

CERT = {
    (7,7,9,9,9,9): ((0,88),(0,9)),
    (9,9,9,11,11,11): ((2816,36),(297,0)),
    (7,9,11,11,11,11): ((0,0,130),(0,0,11)),
}

def possibilities():
    for ds in combinations_with_replacement((7,9,11,15),6):
        e=sum(ds)
        if e%5 or e>72 or (e<72 and 72-e<11):
            continue
        t=e//5
        if max(ds)<=t:
            yield ds

def check(ds, weights):
    m=6
    t=sum(ds)//5
    omitted=[i for i,d in enumerate(ds) for _ in range(t-d)]
    assert len(omitted)==t and 14>t
    edges=[(i,j) for i in range(m) for j,o in enumerate(omitted) if i!=o]
    groups=sorted(set(ds))
    group_at=[groups.index(ds[i]) for i,j in edges]
    u,v=weights
    K=[0]*len(u); T=[0]*len(v)
    for (i,j),g in zip(edges,group_at):
        B=ds[i]
        k=35-B
        T_total=(1052-k)//2
        assert (1052-k)%2==0
        T_high=(B-1)*(B-2)//2+6
        # Deficit at the mark, subtracting all low coactivations
        # on marked-adjacent high pairs, gives the first lower bound.
        D0=(B-1)*(32-B)+4*27
        Xmin=max(D0-(88-3*k), T_total-T_high-k*(k-1)//2,
                 2*(T_total-T_high)-26*k)
        K[g]+=k
        T[g]+=Xmin
    center=F(m*t,m+t)
    assert center<8
    count=0; max_diff=None
    for x in product((0,1), repeat=m):
        if min(x):
            continue
        opts=[]
        for o in omitted:
            present={x[i] for i in range(m) if i!=o}
            opts.append((0,) if len(present)==2 else ((0,1) if 0 in present else (-1,0)))
        for y in product(*opts):
            hits=tuple(x[i]+y[j] for i,j in edges)
            assert set(hits)<={0,1}
            if not any(hits):
                continue
            aa,bb=sum(x),sum(y)
            sq=sum(a*a for a in x)+sum(b*b for b in y)-F((aa-bb)**2,m+t)
            cprod=F(t*aa+m*bb,m+t)
            if sq+(1-cprod)**2/(8-center)>3:
                continue
            rows=[0]*m; cols=[0]*t
            for (i,j),z in zip(edges,hits):
                rows[i]+=z; cols[j]+=z
            # The high common-neighbor count alone cannot exceed the mixed cap.
            if any(rows[i]+cols[j]-2*z>(26 if z else 23)
                   for (i,j),z in zip(edges,hits)):
                continue
            score=sum(z*(v[g]*(rows[i]+cols[j]-2)-u[g])
                      for (i,j),g,z in zip(edges,group_at,hits))
            if max_diff is None or score>max_diff:
                max_diff=score
            assert score<=0
            count+=1
    gap=sum(v0*t0-u0*k0 for v0,t0,u0,k0 in zip(v,T,u,K))
    assert gap>0 and max_diff==0
    print(f'{ds}: patterns={count}; groups={groups}; K={K}; T={T}; u={u}; v={v}; gap={gap}')

assert set(possibilities())==set(CERT)
for ds in possibilities():
    check(ds,CERT[ds])
print('exact: no degree-37/38 pure-five component can have six larger hosts')

rosters={}
for m in range(5,9):
    for ds in combinations_with_replacement((7,9,11,15),m):
        E=sum(ds)
        if E%5 or E>72 or (E<72 and 72-E<11):
            continue
        t=E//5
        if max(ds)<=t:
            rosters.setdefault(m,set()).add((t,ds))
assert rosters[5]=={(7,(7,)*5),(9,(9,)*5),(11,(11,)*5)}
assert {ds for t,ds in rosters[6]}==set(CERT)
assert rosters[7]=={(11,(7,)*4+(9,)*3),(11,(7,)*5+(9,11))}
assert rosters[8]=={(12,(7,)*6+(9,)*2),(12,(7,)*7+(11,))}
for m,t,start,end in ((7,11,5,10),(8,12,7,12)):
    assert 7+11>t and 7+9>t and m-5<5
    assert min(s-F(s*s,m+t) for s in range(start,end+1))>3
    assert min(s-F(s*s,m+t) for s in range(4,t+1))>3
assert (9-1)*(32-9)+4*27-(88-3*26)==282
assert 6*26<282
print('full roster counts for m=5,6,7,8:',[len(rosters[m]) for m in range(5,9)])
print('m=5: prior complete-bipartite exclusions; m=7,8: exact projected norm and triangle obstruction')
print('no pure degree-five high component in this spectrum')
