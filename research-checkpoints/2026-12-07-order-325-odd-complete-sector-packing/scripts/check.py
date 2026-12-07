from fractions import Fraction as F
from itertools import product,combinations,permutations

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


def lower(a,b,h,om,alpha,beta,X=(),gamma=F(0),delta=F(0)):
    edges,ps=projections(a,b,om)
    assert len(edges)==h
    out=[]
    xdeg=sum(j in X for i,j in edges)
    for M in (35,39):
        C=F(325,M)-F(a*b,a+b)
        loss=0
        for y,(q,s,k) in ps.items():
            if (1-s)**2>C*(3-q) or (k%2 and q>=F(9,4)):
                continue
            x=tuple(y[j] for j in X)
            rhs=alpha*sum(y[:a])+beta*sector(y[a:])
            if X:rhs+=gamma*sum(x)+delta*sector(x)
            if q>=rhs:continue
            dx=q-1+(1-s)**2/C
            assert dx>0
            cap=2//dx
            if k>(17 if M==35 else 21):cap=min(cap,1)
            loss+=cap*(rhs-q)
        extra=0 if not X else gamma*(F(len(X)*a*M,a+b)-xdeg)+delta*(9-F(xdeg,len(X)))*(len(X)-1)
        low=alpha*(F(a*b*M,a+b)-h)+beta*(9-F(h,b))*(b-1)+extra-loss
        out.append((len(ps),loss,low,trace(M,a,b,h,low)))
    return out


more=(
 (3,7,21,set(),F(9,7),F(1,2),(F(597,350),F(2247,1250))),
 (7,9,63,set(),F(5,3),F(3,16),(F(2801,560),F(10041,2000))),
 (3,11,23,{(i,j) for A,j in zip(((0,1),(0,1),(0,1),(0,2),(1,2)),range(5),strict=True) for i in A},
  F(13,11),F(71,98),(F(225931,113190),F(275827,134750))),
)
for a,b,m,om,alpha,beta,target in more:
    q=lower(a,b,m,om,alpha,beta)
    assert tuple(r[-1] for r in q)==target
    print((a,b,m),q)
