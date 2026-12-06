from collections import Counter
from itertools import product
import sys,json
Q=set()
for l in open(sys.argv[1]):
 if not l.startswith('['):continue
 m,o,k,R=json.loads(l)
 H=Counter(sum(sum(a*b for a,b in zip(x,y))==4 for y in R)for x in R)
 assert set(H)<={6,8,10,12}
 Q.add((H[10],H[8],H[12],H[6]))
G=(102,11,5,4)
S={(0,0,0,0)}
for j in product(*(range(k+1)for k in G)):
 if j not in S:continue
 for z in Q:
  u=tuple(a+b for a,b in zip(j,z))
  if all(a<=b for a,b in zip(u,G)):S.add(u)
assert all((102-11*t,11-9*s,5,4)not in S for t in range(10)for s in range(2))
print('no exceptional-component packing completes the last histogram')
print('cut 1980 impossible; mixed cut at most 1978')
