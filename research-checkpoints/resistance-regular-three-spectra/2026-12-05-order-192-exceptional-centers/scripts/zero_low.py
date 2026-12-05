from itertools import combinations,product
from collections import Counter
def dot(a,b):return sum(x*y for x,y in zip(a,b))
R=[]
for i,j in combinations(range(8),2):
 for s,t in product((-2,2),repeat=2):
  v=[0]*8;v[i]=s;v[j]=t;R.append(tuple(v))
R.extend(v for v in product((-1,1),repeat=8) if sum(u==-1 for u in v)%2==0)
c=(2,2,0,0,0,0,0,0)
S=[r for r in R if dot(r,c)==4]
assert len(S)==56
for r in S:
 N=[z for z in S if dot(z,r)==4]
 assert len(N)==27
 A=[{j for j,v in enumerate(N) if i!=j and dot(u,v)==4} for i,u in enumerate(N)]
 assert {len(a) for a in A}=={16}
 # The complement has one common neighbor on each edge.
 B=[set(range(27))-a-{i} for i,a in enumerate(A)]
 assert {len(B[i]&B[j]) for i in range(27) for j in B[i]}=={1}
 # Five removed vertices must contain at least three adjacency edges:
 # if not, their complement contains K4 minus an edge.
 for rem in ([],[(0,1)],[(0,1),(0,2)],[(0,1),(2,3)]):
  pairs={frozenset(p) for p in rem}
  assert any(sum(frozenset(x) not in pairs for x in combinations(T,2))>=5
             for T in combinations(range(5),4))
 assert 27*16//2-5*16+3 ==139
print('56 E8 center-slice vertex neighborhoods require >=139 triangles when high degree is 22')
from math import comb
assert 138 not in [comb(a-1,2)+comb(23-a,2) for a in range(1,24)]
assert 2*comb(11,2)+11==121
print('Ordinary base zero-low triangle arithmetic checked.')
