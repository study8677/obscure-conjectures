from itertools import product
from collections import Counter
import sys,json
T=Counter()
for l in open(sys.argv[1]):
 if not l.startswith('['):continue
 m,o,k,R=json.loads(l)
 H=Counter(sum(sum(x*y for x,y in zip(a,b))==4 for b in R)for a in R)
 assert set(H)<={6,8,10,12}
 T[(H[10],H[8],H[12],H[6])]+=1
print('exceptional quadruples:',sorted(T.items()))
for g,q in [(g,1)for g in range(5)]+[(0,2),(1,2)]:
 A,B=108-2*g+q,14+g-2*q
 R={(0,0,0,0)}
 for a,b,c,d in product(range(A+1),range(B+1),range(g+1),range(q+1)):
  if (a,b,c,d) not in R:continue
  for x,y,u,v in T:
   if a+x<=A and b+y<=B and c+u<=g and d+v<=q:R.add((a+x,b+y,c+u,d+v))
 assert all((A-11*t,B-9*s,g,q)not in R for t in range(10)for s in range(2))
 print(f'cut 1980: g={g}, q={q}; no ordinary-clique plus exceptional partition')
