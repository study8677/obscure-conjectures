from fractions import Fraction as F
from itertools import product,combinations,combinations_with_replacement,permutations

def projections(a,b,omitted,root=0):
    """Enumerate spanning-tree edge bits, then test the remaining edge bits."""
    n=a+b
    edges=[(i,a+j) for i in range(a) for j in range(b) if (i,j) not in omitted]
    sign=(1,)*a+(-1,)*b
    known={root}
    tree=[]
    while len(known)<n:
        i,j=next((i,j) for i,j in edges if (i in known) != (j in known))
        if j in known:
            i,j=j,i
        known.add(j)
        tree.append((i,j))
    out={}
    for bits in product((0,1),repeat=n-1):
        raw=[0]*n
        for (i,j),bit in zip(tree,bits,strict=True):
            raw[j]=bit-raw[i]
        shift=sum(x*d for x,d in zip(raw,sign,strict=True))
        yy=tuple(n*x-shift*d for x,d in zip(raw,sign,strict=True))
        q2=sum(x*x for x in yy)
        if q2>3*n*n or any(yy[i]+yy[j] not in (0,n) for i,j in edges):
            continue
        q=F(q2,n*n)
        y=tuple(F(x,n) for x in yy)
        s=(b*sum(y[:a])+a*sum(y[a:]))/n
        k=sum(y[i]+y[j] for i,j in edges)
        assert y not in out
        out[y]=q,s,k
    return edges,out

def sector(y):
    return sum(x*x for x in y)-sum(y)**2/len(y)

def trace(m,a,b,h,low):
    return (2*h+low-9*(a+b-1)-F((m-9)*a*b*m,(a+b)*325))/(m-14)


def penalty_bound(a,b,e,ps,weights,sectors):
    M=39
    weights=[(a+b)*w for w in weights]
    degrees=[sum(i in p for p in e) for i in range(a+b)]
    C=F(325,M)-F(a*b,a+b)
    base=sum(w*(F(M*(b if i<a else a),a+b)-degrees[i])
             for i,w in enumerate(weights))
    base+=sum(t*(len(J)-1)*(9-F(sum(degrees[i] for i in J),len(J)))
              for J,t in sectors)
    loss=F(0)
    for y,(q,s,k) in ps.items():
        if (1-s)**2>C*(3-q) or (k%2 and q>=F(9,4)):
            continue
        rhs=sum(w*x for w,x in zip(weights,y,strict=True))
        rhs+=sum(t*sector(tuple(y[i] for i in J)) for J,t in sectors)
        if q>=rhs:
            continue
        d=q-1+(1-s)**2/C
        cap=min(241,2//d) if d>0 else 241
        if k>21:
            cap=min(cap,1)
        loss+=cap*(rhs-q)
    return base-loss

def comp(n,k):
    if k==1:
        yield (n,)
        return
    for a in range(n+1):
        for tail in comp(n-a,k-1):
            yield a,*tail

P=list(combinations(range(4),2))
G=[[P.index(tuple(sorted((s[i],s[j])))) for i,j in P]
   for s in permutations(range(4))]

def run(a,b,h,shapes,weights):
    out=[]
    for om in shapes:
        e=[(i,a+j) for i in range(a) for j in range(b) if (i,j) not in om]
        assert len(e)==h
        d=[sum(i in pair for pair in e) for i in range(a+b)]
        if min(d[i]+d[j]-2 for i,j in e)<6:
            continue
        reachable={0}
        for _ in d:
            for i,j in e:
                if i in reachable or j in reachable:
                    reachable.update((i,j))
        if len(reachable)!=len(d):
            continue
        e2,proj=projections(a,b,om)
        assert e2==e and projections(a,b,om,a+b-1)[1]==proj
        low=max(penalty_bound(a,b,e,proj,w,S) for w,S in weights)
        t=trace(39,a,b,h,low)
        print((a,b,h),sorted(om),len(proj),str(low),str(t))
        out.append((t,low))
    return len(out),min(out)

def four_hub():
    for triple in comp(7,4):
        for single in comp(5,4):
            pairs=tuple(zip(triple,single,strict=True))
            if tuple(sorted(pairs))!=pairs:
                continue
            if any((7-t+s)%2!=1 or 7-t+s<(7 if s else 5) for t,s in pairs):
                continue
            columns=[]
            for i,(t,s) in enumerate(pairs):
                columns.extend([(i,)]*t)
                columns.extend([tuple(j for j in range(4) if j!=i)]*s)
            yield {(i,j) for j,col in enumerate(columns) for i in col}

def three_hub(b):
    for c in comp(b-5,3):
        if any(n%2 for n in c) or tuple(sorted(c))!=c:
            continue
        columns=[()]*5+[tuple(j for j in range(3) if j!=i)
                         for i,n in enumerate(c) for _ in range(n)]
        yield {(i,j) for j,col in enumerate(columns) for i in col}

def sector_all(a,b,t):
    return (tuple(range(a,a+b)),t)

r0=run(3,7,17,three_hub(7),[([F(19,150)]*3+[0]*5+[F(1,150)]*2,
        [sector_all(3,7,F(7,15)),((8,9),F(2,15))])])
r1=run(4,12,26,four_hub(),[([F(5,64)]*4+[0]*12,[sector_all(4,12,F(21,32))])])
r2=run(5,9,41,[{(i,j) for i in range(2) for j in range(2)}],
       [([F(13,126)]*5+[0]*9,[sector_all(5,9,F(5,14))])])
r3=run(3,9,19,three_hub(9),[([F(11,108)]*3+[0]*9,[sector_all(3,9,F(13,20))])])

def large():
    e=[(i,j) for j in range(3,40) for i in range(3) if j==3 or (j-4)//12==i]
    ps={}
    for k in range(3):
        for J in combinations(range(40),k):
            for S in product((-1,1),repeat=k):
                x=[0]*40
                for j,z in zip(J,S,strict=True):
                    x[j]=z
                if not all(x[i]+x[j] in (0,1) for i,j in e):
                    continue
                d=F(sum(x[:3])-sum(x[3:]),40)
                y=tuple(z-d if i<3 else z+d for i,z in enumerate(x))
                ps[y]=sum(z*z for z in y),(37*sum(y[:3])+3*sum(y[3:]))/40,sum(y[i]+y[j] for i,j in e)
    w=[F(39,37*40)]*3+[0]*37
    S=[sector_all(3,37,F(1289,1400))]
    low=penalty_bound(3,37,e,ps,w,S)
    return len(ps),low,trace(39,3,37,39,low)

r4=large()
assert r0==(1,(F(6571,3750),F(2951,30)))
assert r1==(10,(F(21689,8000),F(10341,64)))
assert r2==(1,(F(143,42),F(5531,42)))
assert r3==(2,(F(931,500),F(2313,20)))
assert r4==(818,F(2487813,7400),F(393687,185000))
left=sum(x[1][0] for x in (r0,r1,r2))
right=r1[1][0]+r3[1][0]+r4[2]
assert left==F(2203083,280000)>6 and right==F(9917721,1480000)>6
print(r0,r1,r2,r3,r4)
print('sums',left,right)
