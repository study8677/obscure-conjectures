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



cases=[
 (2,6,12,set(),[(F(1),F(1,4),F(3,4),F(81,70)),(F(7,6),0,F(5,8),F(1189,1000))]),
 (9,9,72,{(i,i) for i in range(9)},[(F(5,3),0,0,F(403,70)),(F(5,3),0,0,F(1473,250))]),
]
for a,b,m,om,rows in cases:
    edges,ps=projections(a,b,om)
    assert len(edges)==m
    for M,(alpha,beta,gamma,t) in zip((35,39),rows,strict=True):
        C=F(325,M)-F(a*b,a+b); loss=0
        for y,(q,s,k) in ps.items():
            if (1-s)**2>C*(3-q) or (k%2 and q>=F(9,4)):
                continue
            rhs=alpha*sum(y[:a])+beta*sector(y[:a])+gamma*sector(y[a:])
            if q>=rhs:continue
            dx=q-1+(1-s)**2/C
            assert dx>0
            cap=2//dx
            if k>(17 if M==35 else 21):cap=min(cap,1)
            loss+=cap*(rhs-q)
        low=alpha*(F(a*b*M,a+b)-m)+beta*(9-F(m,a))*(a-1)+gamma*(9-F(m,b))*(b-1)-loss
        assert trace(M,a,b,m,low)==t
        print((a,b,m),M,len(ps),loss,low,t)
assert F(1189,1000)+F(1473,250)==F(7081,1000)>6
