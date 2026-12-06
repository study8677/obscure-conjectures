from pathlib import Path
from fractions import Fraction as F
from itertools import combinations_with_replacement,combinations,product
from functools import lru_cache
from math import comb
import json

def dot(a,b):return sum(x*y for x,y in zip(a,b))
@lru_cache(None)
def opts(w):
    return [(i,F(i)-F(i*i,w+1),F(i,w+1),comb(w,i)) for i in range(1,w+1) if F(i)-F(i*i,w+1)<=3]

def masks(W):
    n=len(W); C=F(16,3); R=C-sum(F(w,w+1) for w in W)
    assert R>0
    for j in range(1,min(3,n)+1):
        for ids in combinations(range(n),j):
            for p in product(*(opts(W[i]) for i in ids)):
                local=sum(q[1] for q in p)
                if local>3:continue
                z=sum(q[2] for q in p); q=local+(1-z)**2/R
                if q>3:continue
                r=[0]*n; num=1
                for i,info in zip(ids,p):
                    r[i]=info[0];num*=info[3]
                cap=212 if q<=1 else min(212,int(2/(q-1)))
                if sum(r)>44:cap=min(cap,1)
                yield r,cap*num

path=Path(__file__).resolve().parents[1]/'certificates'/'weights.json'
data=json.loads(path.read_text())
assert 2*38<108 and 6*F(12,13)>F(16,3) and 5*F(38,39)<F(16,3)
assert 4*F(12,13)>3
used=set(); L=[]; total=0
for n in (3,4,5):
 for W in combinations_with_replacement(range(12,40,2),n):
    if sum(W)!=108:continue
    u,V=data[str(W)]
    v=dict(V)
    assert len(v)==len(V) and set(v)<={'pop',*(f'pair{i}' for i in range(n))}
    assert len(u)==n and all(type(a) is int for a in u+list(v.values())) and all(a>=0 for a in v.values())
    p=[v.get(f'pair{i}',0) for i in range(n)]
    pop=v.get('pop',0)
    rhs=dot(u,[w*(59-w) for w in W])+dot(p,[w*(w-1)*(52-w) for w in W])+212*pop
    bound=0; count=0
    for r,cap in masks(W):
        coefficient=dot(u,r)+dot(p,[x*(x-1) for x in r])+pop
        bound+=cap*min(0,coefficient)
        count+=1
    gap=bound-rhs
    assert gap>0
    print(f'{W}: {count} mask-size types; integer margin={gap}')
    used.add(str(W));L.append(gap);total+=count
assert used==set(data) and len(used)==337
print(f'337 profiles excluded; {total} mask-size types checked; minimum exact margin {min(L)}')
print('order 320 degree-57/58 with positive roots 4,52,60: spectrum excluded')
