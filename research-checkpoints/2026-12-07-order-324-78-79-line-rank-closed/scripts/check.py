from fractions import Fraction
from itertools import combinations, product

def rank(rows):
    a=[list(map(Fraction,row)) for row in rows]
    r=0
    for j in range(len(a[0])):
        p=next((i for i in range(r,len(a)) if a[i][j]),None)
        if p is None:continue
        a[r],a[p]=a[p],a[r]
        x=a[r][j]
        for i in range(r+1,len(a)):
            if a[i][j]:
                w=a[i][j]/x
                a[i]=[s-w*t for s,t in zip(a[i],a[r])]
        r+=1
        if r==len(a):break
    return r

def fixtures():
    reps=0
    for n in range(1,5):
        universe=list(combinations(range(n),2))
        for flags in product((0,1),repeat=len(universe)):
            edges=[e for m,e in zip(flags,universe) if m]
            seen={0}
            for _ in range(n):
                for u,v in edges:
                    if u in seen or v in seen:seen.update((u,v))
            if len(seen)!=n:continue
            base_degrees=[sum(u in e for e in edges) for u in range(n)]
            for a in product(range(3),repeat=n):
                reps+=1
                signed=[{u:1,v:1} for u,v in edges]
                expected=[base_degrees[u]+base_degrees[v]-2+2*(a[u]+a[v]) for u,v in edges]
                j=n
                for u,amount in enumerate(a):
                    for _ in range(amount):
                        signed.extend(({u:1,j:1},{u:1,j:-1}))
                        expected.extend([base_degrees[u]+2*(amount-1)]*2)
                        j+=1
                assert j==n+sum(a)
                for i,v in enumerate(signed):
                    s=0
                    for k,w in enumerate(signed):
                        dot=sum(x*w.get(r,0) for r,x in v.items())
                        assert dot==(2 if i==k else int(len(v.keys() & w.keys())==1))
                        s+=dot*(i!=k)
                    assert s==expected[i]
                matrix=[[v.get(i,0) for v in signed] for i in range(j)]
                rk=rank(matrix)
                assert rk==j if sum(a) else rk>=n-1
    return reps

def main():
    mult=(1,3,24,296)
    assert sum(mult)==324 and sum(a*b for a,b in zip(mult,(0,12,65,81)))==24*78+300*79
    R=sum(mult[:-1])
    low_count=24
    high_degree=79
    assert R==28 and high_degree-low_count==55
    no_petals=[2*(v-1)-2 for v in range(2,R+2)]
    with_petals=[(2*(v+a)-4,(v-1)+2*(a-1)) for v in range(1,R) for a in range(1,R-v+1)]
    assert len(with_petals)==378
    caps=(max(no_petals),max(x for x,y in with_petals),max(y for x,y in with_petals))
    assert caps==(54,52,52)
    print('rank',R,'minimum internal degree',55,'minimum component order',56)
    print(len(no_petals)+len(with_petals),'base budgets; degree caps',caps)
    print(fixtures(),'small signed-incidence fixtures passed')
if __name__=='__main__':
    main()
