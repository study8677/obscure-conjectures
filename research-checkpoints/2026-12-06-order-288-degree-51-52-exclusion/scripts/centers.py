from fractions import Fraction as F
from itertools import combinations,product

n,d,h,a,b,c,H=(288,51,52,2,48,54,32)
z=F(b*c,n)
diag=lambda x:x*x+(1-b-c)*x+b*c-z
D,DL=diag(h),diag(d)
off=d+h-b-c+z
W=max(i for i in range(d) if (i-off)**2<=D*DL)
assert a*D//(D+off-W)==35
kmin=h-(H-1)
kl=[k for k in range(kmin,36) if (F(1161)-F(k,2)).denominator==1]
assert kl==[22,24,26,28,30,32,34]
assert 2*(h-max(kl)+1)>H
norms=[q for q in range(2,10,2) if q<=F(n,c)]
assert norms==[2,4]
print('connected high subgraph: mixed degrees',kl,'and possible even E8 center norms',norms)
roots=[]
for i,j in combinations(range(8),2):
    for a,b in product((-2,2),repeat=2):
        roots.append(tuple(a if t==i else b if t==j else 0 for t in range(8)))
roots += [r for r in product((-1,1),repeat=8) if sum(r)%4==0]
assert len(set(roots))==len(roots)==240
dot=lambda r,s:sum(x*y for x,y in zip(r,s))
center=(1,)*8
pairs={r for r in roots if dot(center,r)==4}
assert len(pairs)==56
for r in pairs:
    pr=tuple(x-y for x,y in zip(center,r))
    assert pr in pairs and pr!=r and dot(r,pr)==-4
print('norm-2 slice',len(pairs),'roots in',len(pairs)//2,'opposite-compatibility pairs')
center=(4,0,0,0,0,0,0,0)
rows=sorted(r for r in roots if dot(center,r)==4)
assert len(rows)==64 and all(r[0]==1 and all(abs(x)==1 for x in r) for r in rows)
patterns={sum((1<<i) for i,x in enumerate(r[1:]) if x==-1) for r in rows}
assert patterns=={x for x in range(128) if x.bit_count()%2==0}
gens=[127^(1<<i) for i in range(7)]
assert all(len({x^g for g in gens})==7 and all(x^g in patterns for g in gens) for x in patterns)
x=0;cycle=[x]
for g in gens:x^=g;cycle.append(x)
assert len(set(cycle[:-1]))==7 and cycle[-1]==cycle[0]
print('norm-4 incompatibility graph: 64 vertices, degree 7, odd cycle',cycle)
print('independent set size at most 31')
