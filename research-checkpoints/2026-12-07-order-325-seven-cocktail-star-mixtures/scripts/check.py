from fractions import Fraction as F
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import sys,json

local=Path(__file__).resolve().parents[2]/'2026-12-07-order-325-star-cocktail-farkas-certificates'
earlier=Path(sys.argv[1]) if len(sys.argv)==2 else local
witnesses=json.loads((earlier/'certificate.json').read_text())
S=(7,9,11,13)
C=(4,5,6,7)
H=(*S,*(2*k for k in C))
p=(*(F(s,s+1)for s in S),F(1),F(1),F(1),F(1))
tau=tuple((2*s+39*c-s+c*8*(s-1)-9*s-F(30*39,325)*c)/25 for s,c in zip(S,p[:4]))
tau+= (F(97,125),)*4

def packs(n,i=0):
    if i==len(H):
        if n==0:yield ()
        return
    for a in range(n//H[i]+1):
        for rest in packs(n-a*H[i],i+1):yield a,*rest

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

sections=[c for c in packs(84) if dot(c,p)<=F(25,3) and dot(c,tau)<=6]
assert len(sections)==280 and len(witnesses)==219
remain=[c for c in sections if ','.join(map(str,c)) not in witnesses and any(c[:4])]
assert len(remain)==60
assert sum(c[-1]>0 for c in remain)==17
rejected=[]
for c in remain:
    if not c[-1]:continue
    R=F(25,3)-dot(c,p)
    sizes=[s for m,s in zip(c[:4],S,strict=True) for _ in range(m)]
    costs=[F((s-1)**2,4*(s+1)) for s in sizes]
    assert R>0 and any(x<=R for x in costs)
    assert all(x+y>R for x,y in combinations(costs,2))
    assert all(s<=9 for s,x in zip(sizes,costs,strict=True) if x<=R)
    if c[-1]>2:
        rejected.append((c,840*R))
assert len(rejected)==7
assert sorted(x for _,x in rejected)==[1285,1295,1330,1414,1418,1425,1429]
for c,R840 in rejected:
    print(c,R840)

def Cbin(n,r):return comb(n,r) if 0<=r<=n else 0
def K(j,d):
    return sum((-1)**r*Cbin(d,r)*Cbin(7-d,j-r) for r in range(j+1))
kernel={d:2*K(2,d)+K(3,d) for d in (0,2,4,6)}
assert kernel=={0:77,2:-3,4:-3,6:13}
# On each star only the two indicated mark counts have positive
# squared projection at most one and can complement a C7 half.
for s in S:
    assert {k for k in range(1,s+1) if k-F(k*k,s+1)<=1}=={1,s}
    delta=F(1,s+1)
    assert 2*delta< F(1,2)
    assert (F(s-1,2*(s+1)))**2/delta==F((s-1)**2,4*(s+1))
assert 39-14-32//2==9
print('Krawtchouk values',kernel,'remaining mixed cases',len(remain)-len(rejected))
