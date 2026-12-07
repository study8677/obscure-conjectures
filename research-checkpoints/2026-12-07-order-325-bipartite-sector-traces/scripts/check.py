from fractions import Fraction as F
from itertools import product

def projections(a,b,omitted):
    """Enumerate spanning-tree edge bits, then test the remaining edge bits."""
    n=a+b
    edges=[(i,a+j) for i in range(a) for j in range(b) if (i,j) not in omitted]
    sign=(1,)*a+(-1,)*b
    known={0}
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
        y=tuple(F(n*x-shift*d,n) for x,d in zip(raw,sign,strict=True))
        q=sum(x*x for x in y)
        if q>3 or any(y[i]+y[j] not in (0,1) for i,j in edges):
            continue
        s=(b*sum(y[:a])+a*sum(y[a:]))/n
        k=sum(y[i]+y[j] for i,j in edges)
        assert y not in out
        out[y]=q,s,k
    return edges,out

def sector(y):
    return sum(x*x for x in y)-sum(y)**2/len(y)

def trace(m,a,b,h,low):
    return (2*h+low-9*(a+b-1)-F((m-9)*a*b*m,(a+b)*325))/(m-14)

edges,ps=projections(2,8,set())
assert len(ps)==258 and len(edges)==16
for y,(q,s,k) in ps.items():
    rhs=sum(y[:2])+F(1,5)*sector(y[:2])+F(4,5)*sector(y[2:])
    assert q>=rhs
for m,t in [(35,F(216,175)),(39,F(776,625))]:
    low=F(8*m,5)-16+F(1,5)+F(4,5)*49
    assert trace(m,2,8,16,low)==t
    print("K2,8",m,len(ps),low,t)

omitted={(i,j) for i in range(3) for j in range(3) if i!=j}
edges,ps=projections(3,11,omitted)
assert len(ps)==610 and len(edges)==27
for m,t in [(35,F(77227,37730)),(39,F(279267,134750))]:
    C=F(325,m)-F(33,14)
    defects=[]
    for y,(q,s,k) in ps.items():
        if (1-s)**2>C*(3-q) or (k%2 and q>=F(9,4)):
            continue
        rhs=F(13,11)*sum(y[:3])+F(71,98)*sector(y[3:])
        if q<rhs:
            assert rhs-q==F(1,7) and (q,s,k)==(F(12,7),F(11,7),18)
            defects.append(y)
    assert len(defects)==3
    low=F(13,11)*3*(F(11*m,14)-9)+F(71,98)*F(720,11)-F(3 if m==35 else 6,7)
    assert trace(m,3,11,27,low)==t
    print("K3,11 minus C6",m,len(ps),len(defects),low,t)
