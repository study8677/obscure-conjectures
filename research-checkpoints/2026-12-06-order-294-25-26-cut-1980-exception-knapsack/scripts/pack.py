from collections import Counter
from itertools import product
import json,sys
def dot(a,b):return sum(x*y for x,y in zip(a,b))
T=Counter()
for line in open(sys.argv[1]):
 if not line.startswith('['):continue
 m,o,k,roots=json.loads(line)
 D=Counter(sum(dot(x,y)==4 for y in roots)for x in roots)
 assert all(d in (8,10,12)for d in D)
 T[(D[10],D[8],D[12])]+=1
assert set(T)=={(8,6,2),(10,5,1),(4,8,1),(0,12,1),(6,6,2),(8,8,0),(4,11,0),(8,7,0),(0,15,0),(0,10,0)}
print('exceptional tuples (k16,k18,k14), rooted counts:',sorted(T.items()))
for g in range(12):
 A,B=108-2*g,14+g
 seen={(0,0,0)}
 for a,b,c in product(range(A+1),range(B+1),range(g+1)):
  if (a,b,c) not in seen:continue
  for x,y,z in T:
   if a+x<=A and b+y<=B and c+z<=g:seen.add((a+x,b+y,c+z))
 allowed=[]
 for t,s in [(6,0),(7,0),(8,0),(9,0),(9,1)]:
  if (A-11*t,B-9*s,g) in seen:allowed.append((t,s))
 assert not allowed
 print('g',g,'no partition into the 9-/11-cliques and possible exceptional histograms')
