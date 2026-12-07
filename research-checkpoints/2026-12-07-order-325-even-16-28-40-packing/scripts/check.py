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

def four_shapes():
    for c in comp(6,6):
        if any(tuple(c[j] for j in p)<c for p in G):
            continue
        if any(sum(n for n,J in zip(c,P,strict=True) if i in J)%2 for i in range(4)):
            continue
        cols=[J for n,J in zip(c,P,strict=True) for _ in range(n)]
        yield {(i,j) for j,J in enumerate(cols) for i in J}

def five_shapes():
    singles=[(i,)for i in range(5)]
    triples=list(combinations(range(5),3))
    maps={z:[] for z in singles+triples}
    for p in permutations(range(5)):
        for z in maps:
            maps[z].append(tuple(sorted(p[i] for i in z)))
    for a in combinations_with_replacement(triples,2):
        for q in comp(9,5):
            cols=a+tuple(z for z,k in zip(singles,q,strict=True) for _ in range(k))
            if any(sum(i in z for z in cols)%2!=1 for i in range(5)):
                continue
            if any(tuple(sorted(maps[z][j] for z in cols))<tuple(sorted(cols)) for j in range(120)):
                continue
            yield {(i,j) for j,z in enumerate(cols) for i in z}

B=tuple(range(4,14))
R0=run(4,4,16,[set()],[([F(3,16)]*4+[0]*4,[])])
R1=run(4,10,28,four_shapes(),[([F(125,1372)]*4+[F(1,343)]*6+[0]*4,
                               [(B,F(25,49)),(B[6:],F(8,49))])])
R2=run(5,11,40,five_shapes(),[(w,[(tuple(range(5,16)),F(17,32))]) for w in (
          [F(15,176)]*5+[0]*11,[0]*5+[F(15,176)]*11)])
assert R0==(1,(F(239,125),F(86)))
assert R1[0]==8 and R1[1][1]>=130
assert R2==(29,(F(1829,550),F(13245,88)))
t=trace(39,4,10,28,F(130))
s=R0[1][0]+t+R2[1][0]
assert s>6
print(t,s)
