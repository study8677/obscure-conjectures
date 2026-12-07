from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json,sys

source=Path(__file__).resolve().parents[2]/'2026-12-07-order-325-star-cocktail-farkas-certificates'
if len(sys.argv)==2:
    source=Path(sys.argv[1])
prior=json.loads((source/'certificate.json').read_text())
S=(7,9,11,13)
H=(*S,8,10,12,14)
p=(*(F(s,s+1) for s in S),F(1),F(1),F(1),F(1))
t=tuple((2*s+39*c-s+c*8*(s-1)-9*s-F(30*39,325)*c)/25
        for s,c in zip(S,p[:4],strict=True))+(F(97,125),)*4
def counts(n,i=0):
    if i==len(H):
        if n==0:
            yield ()
        return
    for a in range(n//H[i]+1):
        for rest in counts(n-a*H[i],i+1):
            yield a,*rest

def dot(q,w):
    return sum(x*y for x,y in zip(q,w,strict=True))

candidates=[c for c in counts(84) if dot(c,p)<=F(25,3) and dot(c,t)<=6]
mixed=[c for c in candidates if any(c[:4]) and ','.join(map(str,c)) not in prior]
assert len(candidates)==280 and len(prior)==219 and len(mixed)==60
earlier=[c for c in mixed if c[-1]<=2]
assert len(earlier)==53
excluded=[c for c in earlier if c[-1]==2]
assert len(excluded)==7
assert sum(c[-1]==1 for c in earlier)==3
for c in excluded:
    print(c)

# Against any fixed initial word, translating to that word's
# zero mask leaves the 64 words of the even parity class.
V=[v for v in range(128) if v.bit_count()%2==0]
N={v:{w for w in V if (v^w).bit_count()==6} for v in V}
assert len(V)==64 and all(len(z)==7 for z in N.values())
for v,w in combinations(V,2):
    if (v^w).bit_count()>=4:
        assert not N[v]&N[w]

# 7*n-n*(n-1)-8*e >= 0 follows from the squared sign sum.
# Each of the 7*n distance-six neighbors is distinct. Only
# 2*e are in the label and the other ones cannot be used.
bounds={n:64-7*n+2*((8*n-n*n)//8) for n in range(5,9)}
assert bounds=={5:31,6:24,7:15,8:8}
assert all(bounds[n]<28 for n in (6,7,8))
assert 2*((28+4)//5)>10
print('word upper bounds by label sizes',bounds,'mixed remaining',len(earlier)-len(excluded))

# Construct the labels' rational Gram entries by adding the
# residual line to the ordinary star projections.
for s in (7,9):
    d=F(1,s+1)
    sets=[{i} for i in range(s)]+[set(range(s))]
    line_sign=[1]*s+[-1]
    for i,L in enumerate(sets):
        for j,K in enumerate(sets):
            G=len(K&L)-d*len(K)*len(L)+d*line_sign[i]*line_sign[j]
            assert G==int(i==j)
        common=d*len(L)+line_sign[i]*F(s-1,2*(s+1))
        assert common==F(1,2)
    possible=[]
    for bits in range(1<<s):
        K={i for i in range(s) if bits>>i&1}
        for z in (F(-3,2),F(-1,2),F(1,2)):
            q=[z+int(i in K) for i in range(s)]+[-z]
            norm=sum(x*x for x in q)
            if norm>2:
                continue
            assert norm==2
            if sum(q)==0:
                assert z==F(-1,2) and len(K)==3
                possible.append(K)
    if s==9:
        assert not possible
    else:
        assert {tuple(sorted(K)) for K in possible}==set(combinations(range(7),3))
        for K,L in combinations(possible,2):
            full=1+sum((F(1,2) if i in K else F(-1,2))*
                       (F(1,2) if i in L else F(-1,2)) for i in range(7))+F(1,4)
            assert full==len(K&L)
        assert len(list(combinations(range(7),2)))//3==7<9
last=[c for c in earlier if c[-1]==1]
assert len(last)==3
for c in last:
    print('one-C7 profile also excluded',c)
final=[c for c in earlier if c[-1]==0]
assert len(final)==43
print('mixed profiles after owner-mark obstruction',len(final))
