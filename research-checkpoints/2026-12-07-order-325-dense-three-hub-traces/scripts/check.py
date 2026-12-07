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

from collections import Counter
def run(b,h,config,alpha,beta,m):
    omitted=set()
    leaf=0
    for sites,n in zip(((0,1),(0,2),(1,2)),config,strict=True):
        for _ in range(n):
            omitted.update((i,leaf) for i in sites)
            leaf+=1
    edges,ps=projections(3,b,omitted)
    assert len(edges)==h
    C=F(325,m)-F(3*b,3+b)
    loss=F(0)
    defects=Counter()
    min_cap=14 if m==35 else 18
    for y,(q,s,k) in ps.items():
        if (1-s)**2>C*(3-q) or (k%2 and q>=F(9,4)):
            continue
        d=alpha*sum(y[:3])+beta*sector(y[3:])-q
        if d<=0:
            continue
        dx=q-1+(1-s)**2/C
        assert dx>0
        cap=2//dx
        if k>min_cap+3:
            cap=min(cap,1)
        loss+=cap*d
        defects[(d,cap)]+=1
    low=alpha*(F(3*b*m,3+b)-h)+beta*F((9*b-h)*(b-1),b)-loss
    return len(ps),dict(defects),loss,low,trace(m,3,b,h,low)
spec=[
    (9,23,(2,0,0),F(11,9),F(13,20)),
    (11,25,(4,0,0),F(13,11),F(71,98)),
    (11,25,(2,2,0),F(13,11),F(71,98)),
    (13,27,(6,0,0),F(15,13),F(137,176)),
    (13,27,(4,2,0),F(15,13),F(137,176)),
    (13,27,(2,2,2),F(15,13),F(137,176)),
]
expected=[
    (535, (F(21,5), F(21,5)), (F(109,60), F(947,500))),
    (638, (F(4,7), F(6,7)), (F(76397,37730), F(277547,134750))),
    (630, (F(5,7), F(6,7)), (F(228421,113190), F(277547,134750))),
    (1244, (F(1,2), F(3,4)), (F(499087,240240), F(602619,286000))),
    (1220, (F(1,2), F(3,4)), (F(499087,240240), F(602619,286000))),
    (1212, (F(3,8), F(3,4)), (F(166839,80080), F(602619,286000))),
]
for stat,(num,losses,ts) in zip(spec,expected,strict=True):
    for m,d,t in zip((35,39),losses,ts,strict=True):
        out=run(*stat,m)
        assert (out[0],out[2],out[4])==(num,d,t)
        print(stat[:3],m,out,flush=True)
