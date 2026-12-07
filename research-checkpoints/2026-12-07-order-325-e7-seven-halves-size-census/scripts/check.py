from math import comb
from itertools import product
from fractions import Fraction as F
B=[[24,12,16,8,18,12,6],[12,7,8,4,9,6,3],
    [16,8,12,6,12,8,4],[8,4,6,4,6,4,2],[18,9,12,6,15,10,5],
    [12,6,8,4,10,8,4],[6,3,4,2,5,4,3]]
E={(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)}
A=[[2 if i==j else -int(tuple(sorted((i,j))) in E)for j in range(7)]for i in range(7)]
assert all(sum(A[i][k]*B[k][j]for k in range(7))==2*(i==j)for i,j in product(range(7),repeat=2))
dots=lambda X,y:tuple(sum(a*b for a,b in zip(row,y))for row in X)
scalar=lambda x,y:sum(a*b for a,b in zip(x,y))
roots={tuple(int(i==j)for i in range(7))for j in range(7)}
while True:
 extra={tuple(a-d*(i==j)for i,a in enumerate(x))for x in roots for j,d in enumerate(dots(A,x))}
 if extra<=roots:break
 roots|=extra
assert len(roots)==126

def invert(B):
    M=[[F(x) for x in row]+[F(i==j) for j in range(len(B))] for i,row in enumerate(B)]
    for i in range(len(B)):
        t=next((k for k in range(i,len(B)) if M[k][i]),None)
        if t is None:return None
        M[t],M[i]=M[i],M[t]
        d=M[i][i]
        M[i]=[x/d for x in M[i]]
        for j in range(len(B)):
            if j!=i:
                a=M[j][i]
                M[j]=[x-a*y for x,y in zip(M[j],M[i])]
    return tuple(tuple(M[i][len(B):]) for i in range(len(B)))


from itertools import combinations
from functools import lru_cache
from collections import Counter
W={w for w in product(range(-2,3),repeat=7) if scalar(w,dots(B,w))==7}
w=min(W)
orb={w}
while True:
    more={tuple(x[i]-x[j]*A[j][i] for i in range(7))
          for x in orb for j in range(7)}
    if more<=orb:
        break
    orb|=more
assert len(W)==576 and W==orb
S=sorted(r for r in roots if scalar(r,w)==1)
assert len(S)==35
G=[[scalar(x,dots(A,y)) for y in S] for x in S]
triples=[
    (4,5,6),(3,5,6),(3,4,6),(2,5,6),(2,4,6),(2,3,6),(1,5,6),
    (1,4,6),(0,5,6),(0,4,6),(1,3,6),(0,3,6),(3,4,5),(1,2,6),
    (0,2,6),(2,4,5),(2,3,5),(2,3,4),(0,1,6),(1,4,5),(0,4,5),
    (1,3,5),(1,3,4),(0,3,5),(0,3,4),(1,2,5),(1,2,4),(0,2,5),
    (0,2,4),(1,2,3),(0,2,3),(0,1,5),(0,1,4),(0,1,3),(0,1,2)]
assert set(triples)==set(combinations(range(7),3))
assert all(G[i][j]==len(set(triples[i])&set(triples[j]))-1 for i in range(35) for j in range(35))
N=[sum(1<<j for j,g in enumerate(row) if g<0) for row in G]
P=[sum(1<<j for j,g in enumerate(row) if g==1) for row in G]

@lru_cache(None)
def independence(mask):
    if not mask:
        return 0
    i=max((j for j in range(35) if mask>>j&1),key=lambda j:(mask&N[j]).bit_count())
    rest=mask^(1<<i)
    with_i=1+independence(rest&~N[i])
    return with_i if not mask&N[i] else max(with_i,independence(rest))

def iter_size(mask,need,J=()):
    if not need:
        yield J
        return
    if independence(mask)<need:
        return
    i=(mask&-mask).bit_length()-1
    rest=mask^(1<<i)
    yield from iter_size(rest,need,J)
    yield from iter_size(rest&~N[i],need-1,J+(i,))

def projections(J,B,inv):
    for bits in product((0,1),repeat=7):
        c=dots(inv,bits)
        q=scalar(bits,c)
        s=sum(c)
        if q>3 or q>=s:
            continue
        assert any(sum(G[i][j]*z for j,z in zip(B,c,strict=True)) not in (0,1)
                   for i in J)

full=(1<<35)-1
assert independence(full)==15
counts=[300855,317730,221865,100296,29295,5950,910,105,7]
wanted={10:{5:63},12:{6:245},13:{7:35},15:{6:7}}
for m in range(7,16):
    count=0
    hist=Counter()
    for J in iter_size(full,m):
        count+=1
        mask=sum(1<<i for i in J)
        if any((deg:=(P[i]&mask).bit_count())<6 or deg%2 for i in J):
            continue
        basis=[]
        for i in J:
            T=basis+[i]
            z=invert([[G[j][k] for k in T] for j in T])
            if z is not None:
                basis=T
                inv=z
        hist[len(basis)]+=1
        if len(basis)==7:
            projections(J,basis,inv)
    assert count==counts[m-7] and hist==wanted.get(m,{})
    print(m,count,dict(hist))
assert (2*13+F(39*7,2)-13-9*7-F(30*39*7,2*325))/25==F(739,250)
print('lower trace',F(739,250))

# An independent replay of the odd 3-by-11 m19 hub-degree contradiction.
cases=[(i,j,7-i-j) for i in range(8) for j in range(8-i)
       if i%2 and j%2 and (7-i-j)%2]
assert len(cases)==6 and all(min(t)<3 for t in cases)
print('odd 3-by-11 labeled private-leaf allocations ruled out',len(cases))
