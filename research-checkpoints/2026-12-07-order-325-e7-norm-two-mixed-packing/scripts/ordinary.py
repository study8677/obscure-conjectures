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

def five_shapes():
    for c in comp(10,5):
        if sorted(c)!=list(c) or any(n%2 or n>6 for n in c):
            continue
        yield {(i,j) for j,i in enumerate([i for i,n in enumerate(c) for _ in range(n)])}

def four_shapes():
    for c in comp(10,6):
        if any(tuple(c[j] for j in p)<c for p in G):
            continue
        counts=[sum(n for n,J in zip(c,P,strict=True) if i in J) for i in range(4)]
        if any(n%2 or n>6 for n in counts):
            continue
        cols=[J for n,J in zip(c,P,strict=True) for _ in range(n)]
        yield {(i,j) for j,J in enumerate(cols) for i in J}

if __name__=='__main__':
    r0=run(5,10,40,five_shapes(),
           [([0]*5+[F(7,75)]*10,[(tuple(range(5,15)),F(4,9))])])
    r1=run(4,12,28,four_shapes(),
           [([0]*4+[F(99,1280)]*10+[F(21,256)]*2,
             [(tuple(range(4,16)),F(9,20)),(tuple(range(4,14)),F(1,4))])])
    assert r0==(5,(F(244,75),F(418,3))) and r1==(11,(F(1339,500),F(627,4)))
    assert F(119,125)+r0[1][0]+r1[1][0]==F(413,60)>6
    print(r0,r1)
