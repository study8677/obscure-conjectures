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
            cap=(171 if M==35 else 241) if dx<=0 else 2//dx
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

def odd3(b,m):
    for C in comp((3*b-m)//2,3):
        if tuple(sorted(C))!=C or len({i%2 for i in C})!=1:continue
        om=set();j=0
        for pair,n in zip(((0,1),(0,2),(1,2)),C,strict=True):
            for _ in range(n):om.update((i,j) for i in pair);j+=1
        yield om
r1=parts(3,9,27,[set()],(F(11,9),F(13,20)))
r2=parts(3,11,21,odd3(11,21),(F(13,11),F(17,25),tuple(range(3,9)),F(-1,100),F(3,50)))
r3=parts(3,13,23,odd3(13,23),(F(15,13),F(137,176)))
print(r1,r2,r3,flush=True)
assert r1==(1,(F(263,140),F(963,500)))
assert r2==(3,(F(9451,4900),F(4971,2500)))
assert r3==(4,(F(490387,240240),F(596779,286000)))
S=F(1261,1750)
M=39;b=13
for k in range(b+1):assert k-F(k*k,b+1)==F(k,b+1)+F(b,b+1)*(k-F(k*k,b))
low=F(b*M,b+1)-b+F(b,b+1)*8*(b-1)
assert trace(M,1,b,b,low)==S
print("packing",sum(r[1][1]for r in (r1,r2,r3))+S)
assert sum(r[1][1]for r in (r1,r2,r3))+S==F(67283329,10010000)>6
