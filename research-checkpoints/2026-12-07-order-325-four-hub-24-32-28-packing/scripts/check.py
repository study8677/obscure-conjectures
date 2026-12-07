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
def odd4(b,m):
    triples=(4*b-m-b)//2
    for t in comp(triples,4):
        for s in comp(b-triples,4):
            if any((s[i]+triples-t[i])%2!=1 for i in range(4)):continue
            z=tuple(zip(t,s,strict=True))
            if z!=tuple(sorted(z)):continue
            om=set();j=0
            for i,(_,ns) in enumerate(z):
                for _ in range(ns):
                    om.add((i,j));j+=1
            for i,(nt,_) in enumerate(z):
                for _ in range(nt):
                    om.update((k,j) for k in range(4) if k!=i);j+=1
            yield om
r1=parts(4,8,24,even4(8,24),(F(149,112),F(1,6),tuple(range(4,8)),F(5,56),F(5,14)))
r2=parts(4,9,32,even4(9,32),(F(13,10),F(23,50),tuple(range(4,6)),F(1,100),F(1,25)))
r3=parts(4,10,28,odd4(10,28),(F(46,35),F(32,63),tuple(range(4,13)),F(-1,63),F(1,14)))
print(r1,r2,r3,flush=True)
assert r1==(4,(F(5011,2205),F(2109,875)))
assert r3==(4,(F(1889,735),F(2329,875)))
assert r2==(1,(F(146894,61425),F(182606,73125)))
assert sum(r[1][1]for r in (r1,r2,r3))==F(553496,73125)>6
