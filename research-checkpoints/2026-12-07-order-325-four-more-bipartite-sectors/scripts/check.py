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

from collections import Counter
def omitted_three(config):
    omitted=set()
    leaf=0
    for sites,n in zip(((0,1),(0,2),(1,2)),config,strict=True):
        for _ in range(n):
            omitted.update((i,leaf) for i in sites)
            leaf+=1
    return omitted

def run(a,b,h,omitted,alpha,beta,gamma=0,delta=0):
    edges,ps=projections(a,b,omitted)
    assert len(edges)==h
    result=[]
    for m in (35,39):
        C=F(325,m)-F(a*b,a+b)
        loss=F(0)
        defects=Counter()
        min_cap=14 if m==35 else 18
        for y,(q,s,k) in ps.items():
            if (1-s)**2>C*(3-q) or (k%2 and q>=F(9,4)):
                continue
            rhs=alpha*sum(y[:a])+beta*sector(y[a:])
            if gamma:rhs+=gamma*sum(y[a:a+2])+delta*sector(y[a:a+2])
            d=rhs-q
            if d<=0:
                continue
            dx=q-1+(1-s)**2/C
            assert dx>0
            cap=2//dx
            if k>min_cap+3:
                cap=min(cap,1)
            loss+=cap*d
            defects[(d,cap)]+=1
        low=alpha*(F(a*b*m,a+b)-h)+beta*F((9*b-h)*(b-1),b)-loss
        if gamma:
            assert a==4 and b==8 and h==28
            low+=gamma*(F(2*a*m,a+b)-4)+delta*7
        result.append((len(ps),loss,low,trace(m,a,b,h,low)))
    return result

def compositions(n,d):
    if d==1:
        yield (n,)
        return
    for a in range(n+1):
        for tail in compositions(n-a,d-1):
            yield a,*tail

def profiles(m):
    triples=(48-m-12)//2
    for t in compositions(triples,4):
        for s in compositions(12-triples,4):
            if all((s[i]+triples-t[i])%2==1 for i in range(4)):
                row=tuple(zip(t,s,strict=True))
                if row==tuple(sorted(row)):
                    yield row

def om_four(profile):
    j=0
    om=set()
    for i,(t,s) in enumerate(profile):
        for _ in range(t):
            om.update((r,j) for r in range(4) if r!=i)
            j+=1
        for _ in range(s):
            om.add((i,j))
            j+=1
    return om

def minimum_degree(ed):
    return min(sum(x==i for x,y in ed)+sum(y==j for x,y in ed)-2 for i,j in ed)

rows=[]
for c in compositions(12,3):
    if c!=tuple(sorted(c)) or any(x%2 for x in c): continue
    z=0;om=set()
    for i,sz in enumerate(c):
        for _ in range(sz):
            om.add((i,z));z+=1
    ed=[(i,j) for i in range(3) for j in range(12) if (i,j) not in om]
    if minimum_degree(ed)<6 or len({i for i,j in ed})<3:continue
    res=run(3,12,24,om,F(7,6),F(3,4))
    rows.append(res)
    print((3,12,24),c,res,flush=True)
assert len(rows)==3
assert tuple(min(r[i][-1] for r in rows) for i in range(2))==(F(4183,2100),F(5111,2500))

om={(i,j) for i in range(2) for j in range(2)}
res=run(4,8,28,om,F(113,84),F(2,7),F(5,42),F(5,21))
assert tuple(r[-1] for r in res)==(F(5081,2205),F(6397,2625))
print((4,8,28),res,flush=True)

rows=[]
for profile in profiles(32):
    om=om_four(profile)
    ed=[(i,j) for i in range(4) for j in range(12) if (i,j) not in om]
    if minimum_degree(ed)<6:continue
    res=run(4,12,32,om,F(5,4),F(21,32))
    rows.append(res)
    print((4,12,32),profile,res,flush=True)
assert len(rows)==13
assert tuple(min(r[i][-1] for r in rows) for i in range(2))==(F(2997,1120),F(10987,4000))

res=run(5,9,45,set(),F(13,9),F(5,14))
assert tuple(r[-1] for r in res)==(F(143,42),F(241,70))
print((5,9,45),res,flush=True)
