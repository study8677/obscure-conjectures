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
P=list(combinations(range(4),2))
G=[[P.index(tuple(sorted((s[i],s[j])))) for i,j in P] for s in permutations(range(4))]
def even4(b,m):
    for n in comp((4*b-m)//2,6):
        if any(sum(x for J,x in zip(P,n,strict=True) if i in J)%2!=b%2 for i in range(4)):
            continue
        if any(tuple(n[j] for j in p)<n for p in G):continue
        om=set()
        j=0
        for J,x in zip(P,n,strict=True):
            for _ in range(x):
                om.update((i,j) for i in J)
                j+=1
        yield om
def even3(b):
    for f in comp(b,3):
        if any(x%2!=b%2 for x in f) or tuple(sorted(f))!=f:continue
        k=0;om=set()
        for i,x in enumerate(f):
            for _ in range(x):om.add((i,k));k+=1
        yield om
assert parts(3,11,22,even3(11),(F(13,11),F(71,98)))==(2,(F(2893,1470),F(3541,1750)))
assert parts(4,11,32,even4(11,32),(F(802,625),F(209,375),tuple(range(4,10)),F(-12,625),F(72,625)))==(7,(F(272,105),F(5024,1875)))
assert parts(4,12,30,even4(12,30),(F(143,112),F(15,28),tuple(range(4,13)),F(-1,28),F(9,56)))==(8,(F(2543,980),F(9393,3500)))
assert parts(7,9,59,[{(i,j) for i in range(2) for j in range(2)}],(F(5,3),F(3,16)))==(1,(F(24719,5040),F(29963,6000)))
assert F(3541,1750)+F(5024,1875)+F(9393,3500)==F(387797,52500)>6
for M,t in [(35,F(99,140)),(39,F(1067,1500))]:
    b=11
    for k in range(b+1):
        q=k-F(k*k,b+1)
        w=F(k,b+1)
        e=k-F(k*k,b)
        assert q==w+F(b,b+1)*e
    low=F(b*M,b+1)-b+F(b,b+1)*8*(b-1)
    assert trace(M,1,b,b,low)==t
    print((1,b,b),M,low,t)
assert F(97,125)+F(1067,1500)+F(29963,6000)==F(38887,6000)>6
