from collections import Counter
from itertools import product
import sys,json
C=Counter()
for line in open(sys.argv[1]):
 if not line.startswith('['):continue
 m,o,mask,R=json.loads(line)
 H=Counter(sum(sum(x*y for x,y in zip(a,b))==4 for b in R)for a in R)
 assert set(H)<={8,10,12}
 C[(H[10],H[8],H[12])]+=1
assert set(C)=={(8,6,2),(10,5,1),(4,8,1),(0,12,1),(6,6,2),(8,8,0),(4,11,0),(8,7,0),(0,15,0),(0,10,0)}
print('exceptional tuples, rooted copies:',sorted(C.items()))
for g in range(17):
 a,b=108-2*g,14+g
 reach={(0,0,0)}
 for x,y,z in product(range(a+1),range(b+1),range(g+1)):
  if (x,y,z) not in reach:continue
  for u,v,w in C:
   if x+u<=a and y+v<=b and z+w<=g:reach.add((x+u,y+v,z+w))
 out=[]
 for t,s,j,k in product(range(10),range(4),range(2),range(2)):
  if (a-11*t,b-9*s-16*k,g-13*j) in reach:
   out.append((t,s,j,k))
 assert out==([(6,0,1,1)] if g==16 else [])
 print(g,out)
