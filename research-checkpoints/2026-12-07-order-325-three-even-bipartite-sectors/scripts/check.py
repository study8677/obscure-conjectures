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

om={(i,j) for i in range(3) for j in range(3) if i!=j}
q=lower(8,8,58,om,F(13,8),0)
assert tuple(r[-1] for r in q)==(F(687,140),F(2517,500))
print((8,8,58),q)
q=lower(4,8,26,om,F(29,22),F(8,33),tuple(range(4,7)),F(5,33),F(5,22))
assert tuple(r[-1] for r in q)==(F(7858,3465),F(9926,4125))
print((4,8,26),q)

def comp(n,k):
    if k==1:yield (n,);return
    for a in range(n+1):
        for t in comp(n-a,k-1):yield a,*t
P=list(combinations(range(4),2))
move=[[P.index(tuple(sorted((s[i],s[j])))) for i,j in P] for s in permutations(range(4))]
allrows=[]
for n in comp(8,6):
    if any(sum(x for A,x in zip(P,n,strict=True) if i in A)%2 for i in range(4)):continue
    if any(tuple(n[j] for j in p)<n for p in move):continue
    j=0;om=set()
    for A,x in zip(P,n,strict=True):
        for _ in range(x):
            om.update((i,j) for i in A)
            j+=1
    assert j==8
    q=lower(4,12,32,om,F(49,38),F(21,38),tuple(range(4,12)),F(-9,152),F(3,19))
    allrows.append(q)
    print((4,12,32),n,q,flush=True)
assert len(allrows)==17
assert tuple(min(q[i][-1] for q in allrows) for i in range(2))==(F(20813,7980),F(25601,9500))
