from itertools import combinations
from e8_center_187 import vecs,ip

R=list(vecs())
c=(1,)*8
assert len(R)==len(set(R))==240
pairs=list(combinations(range(8),2))
p=[tuple(2 if i in a else 0 for i in range(8)) for a in pairs]
q=[tuple(x-y for x,y in zip(c,v)) for v in p]
assert set(p+q)=={r for r in R if ip(r,c)==4}
assert all(ip(a,b)==-4 for a,b in zip(p,q))
D=lambda x,y:x!=y and bool(set(x)&set(y))
assert all(ip(p[i],p[j])==4*D(a,b) and ip(p[i],q[j])==4*(1-D(a,b))
           for i,a in enumerate(pairs) for j,b in enumerate(pairs) if i!=j)
for a,b in combinations(pairs,2):
 deg=[sum(D(u,v) for v in pairs if v not in (a,b)) for u in pairs if u not in (a,b)]
 assert {d%2 for d in deg}=={0,1}
for a in pairs:
 T=[u for u in pairs if u!=a]
 assert {sum(D(u,v) if D(u,a)==D(v,a) else (u!=v and not D(u,v)) for v in T) for u in T}=={16}
S=list(combinations(range(8),3))
for t in S:
 others=set(range(8))-set(t)
 rr=[tuple(-1 if i in (*t,j) else 1 for i in range(8)) for j in others]
 assert all(ip(a,b)==4 for a,b in combinations(rr,2))
 assert all(sum(abs(ip(a,u))==4 for u in p)==12 for a in rr)
 for j in others:
  assert sum(abs(ip(a,p[pairs.index(tuple(sorted((i,j))))]))==4 for a in rr for i in t)==len(t)
print('PASS: all E8 slice identities, 406 deletion fixtures, and 56 stars.')
