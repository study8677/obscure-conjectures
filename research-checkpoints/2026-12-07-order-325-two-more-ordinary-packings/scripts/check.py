from fractions import Fraction as F
from itertools import product,combinations,permutations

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

def profiles(a,b,h,odd):
    if odd:
        # In these two sizes every odd leaf has degree three.
        assert a==4 and h==3*b
        for counts in comp(b,a):
            if tuple(sorted(counts))!=counts or any((b-n)%2!=1 for n in counts):
                continue
            omitted=set()
            k=0
            for i,n in enumerate(counts):
                for _ in range(n):
                    omitted.add((i,k))
                    k+=1
            yield counts,omitted
    elif a==3:
        # Every even leaf has degree two.
        assert h==2*b
        for counts in comp(b,a):
            if tuple(sorted(counts))!=counts or any((b-n)%2 for n in counts):
                continue
            omitted=set()
            k=0
            for i,n in enumerate(counts):
                for _ in range(n):
                    omitted.add((i,k))
                    k+=1
            yield counts,omitted
    else:
        assert a==4
        for counts in comp((4*b-h)//2,6):
            if any(sum(n for J,n in zip(P,counts,strict=True) if i in J)%2!=b%2 for i in range(a)):
                continue
            if any(tuple(counts[j] for j in p)<counts for p in G):
                continue
            omitted=set()
            k=0
            for J,n in zip(P,counts,strict=True):
                for _ in range(n):
                    omitted.update((i,k) for i in J)
                    k+=1
            yield counts,omitted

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

def choices(a,b,h):
    L=tuple(range(a,a+b))
    def weight(x,y):
        return [x]*a+[y]*b
    if (a,b,h)==(4,8,24):
        yield weight(0,F(11,96)),[(L,F(5,12))]
    if (a,b,h)==(4,10,30):
        yield weight(0,F(13,140)),[(L,F(4,7))]
    if (a,b,h)==(3,10,20):
        yield weight(0,F(6,65)),[(L,F(9,13))]
    if (a,b,h)==(4,9,30):
        X=L[:3]
        yield [F(536,5239)]*a+[F(4,5239)]*3+[0]*6,[(L,F(189,403)),(X,F(24,403))]
    if (a,b,h)==(4,10,32):
        X=L[:4]
        ss=[(L,F(229,441)),(X,F(4,49))]
        yield [0]*a+[F(649,6860)]*4+[F(629,6860)]*6,ss
        yield [F(629,6860)]*a+[F(1,343)]*4+[0]*6,ss

def run(a,b,h,odd):
    results=[]
    for profile,om in profiles(a,b,h,odd):
        E=[(i,a+j) for i in range(a) for j in range(b) if (i,j) not in om]
        assert len(E)==h
        D=[sum(i in p for p in E) for i in range(a+b)]
        if min(D[i]+D[j]-2 for i,j in E)<6:
            continue
        connected={0}
        for _ in D:
            for i,j in E:
                if i in connected or j in connected:
                    connected.update((i,j))
        if len(connected)<len(D):
            continue
        E2,ps=projections(a,b,om)
        assert E2==E
        assert ps==projections(a,b,om,a+b-1)[1]
        low=max(penalty_bound(a,b,E,ps,w,S) for w,S in choices(a,b,h))
        t=trace(39,a,b,h,low)
        print((a,b,h),profile,len(ps),str(low),str(t),flush=True)
        results.append((t,low))
    print('minimum',a,b,h,len(results),tuple(map(str,min(results))),flush=True)
    return len(results),min(results)
if __name__=='__main__':
    results=[run(*row) for row in [(4,8,24,True),(4,9,30,False),(4,10,30,True),(3,10,20,False),(4,10,32,False)]]
    ts=[t for _,(t,_) in results]
    assert results==[
        (1,(F(649,250),F(251,2))),
        (1,(F(129432,50375),F(49248,403))),
        (2,(F(67,25),F(940,7))),
        (1,(F(604,325),F(1596,13))),
        (4,(F(15942,6125),F(31447,245))),
    ]
    assert sum(ts[:3])==F(790421,100750)>6
    assert ts[3]+2*ts[4]==F(562472,79625)>6
    print('sums',sum(ts[:3]),ts[3]+2*ts[4])
