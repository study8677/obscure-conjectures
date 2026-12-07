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


def comp(n,k):
    if k==1:yield (n,);return
    for a in range(n+1):
        for x in comp(n-a,k-1):yield a,*x
def parts(a,b,m,X,params):
    rows=[]
    for om in X:
        ed=[(i,j) for i in range(a) for j in range(b) if (i,j) not in om]
        if min(sum(x==i for x,y in ed)+sum(y==j for x,y in ed)-2 for i,j in ed)<6:
            continue
        if len({i for i,j in ed})<a:continue
        row=lower(a,b,m,om,*params)
        rows.append(row)
        print((a,b,m),len(rows),row,flush=True)
    return len(rows),tuple(min(r[i][-1] for r in rows) for i in range(2))
def odd4(b,m):
    triples=(4*b-m-b)//2
    for t in comp(triples,4):
        for s in comp(b-triples,4):
            if any((s[i]+triples-t[i])%2!=1 for i in range(4)):continue
            z=tuple(zip(t,s,strict=True))
            if z!=tuple(sorted(z)):continue
            om=set();j=0
            for i,(nt,ns) in enumerate(z):
                for _ in range(nt):
                    om.update((k,j) for k in range(4) if k!=i)
                    j+=1
                for _ in range(ns):
                    om.add((i,j))
                    j+=1
            yield om
c6={(i,j) for i in range(3) for j in range(3) if i!=j}
assert parts(3,9,21,[c6],(F(11,9),F(5,8),tuple(range(3,6)),F(0),F(1,12)))==(1,(F(2267,1260),F(2819,1500)))
assert parts(4,12,28,odd4(12,28),(F(5,4),F(21,32)))==(15,(F(317,120),F(2723,1000)))
assert parts(5,7,35,[set()],(F(11,7),F(1,36)))==(1,(F(727,252),F(919,300)))
assert parts(7,9,57,[c6],(F(5,3),F(3,16)))==(1,(F(8173,1680),F(9961,2000)))
assert F(2819,1500)+F(2723,1000)+F(919,300)>6
assert F(9961,2000)+F(97,125)+F(1261,1750)>6
