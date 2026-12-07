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

def shapes():
    for c in comp(5,6):
        if any(sum(n for n,J in zip(c,P,strict=True) if i in J)%2 for i in range(4)):
            continue
        if any(tuple(c[j] for j in p)<c for p in G):
            continue
        cols=[J for n,J in zip(c,P,strict=True) for _ in range(n)]
        yield {(i,j) for j,J in enumerate(cols) for i in J}

r0=run(4,7,24,[{(0,0),(1,0),(2,1),(3,1)}],
       [([F(41,363)]*4+[F(5,363)]*2+[0]*5,[(tuple(range(4,11)),F(7,33)),((4,5),F(10,33))])])
L=tuple(range(4,14))
ss=[(L,F(47,91)),(L[:5],F(10,91))]
r1=run(4,10,30,shapes(),
       [([F(9,100)]*4+[F(3,1000)]*5+[0]*5,ss),
        ([0]*4+[F(47,500)]*5+[F(9,100)]*5,ss)])
assert r0[0]==1 and r0[1][1]>=102 and r1[0]==2 and r1[1][1]>=124
t0=trace(39,4,7,24,F(102))
t1=trace(39,4,10,30,F(124))
assert t0+2*t1>6
print(t0,t1,t0+2*t1)
