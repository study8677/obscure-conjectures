from itertools import combinations,product
from collections import Counter
import json
C=Counter()
for NA in range(8,12):
 for NB in range(1,13-NA):
  for E in (3,4):
   d=4*NB+E-NA
   if d<2 or d>NA:continue
   for inside in combinations(list(combinations(range(d),2)),E):
    ip=[0]*NA
    for i,j in inside:ip[i]+=1;ip[j]+=1
    target=[(4 if i<d else 2)-ip[i] for i in range(NA)]
    if min(target)<0 or max(target)>NB:continue
    masks=[sum(1<<i for i in r)for r in combinations(range(NA),8)]
    from itertools import combinations_with_replacement
    for star in combinations_with_replacement(masks,NB):
     if [sum(x>>i&1 for x in star)for i in range(NA)]!=target:continue
     A=[set()for _ in range(NA+NB)]
     for i,j in inside:A[i].add(j);A[j].add(i)
     for j,w in enumerate(star,NA):
      for i in range(NA):
       if w>>i&1:A[i].add(j);A[j].add(i)
     if not all(len(A[i]&A[j])>=2 for i,j in inside):continue
     seen={0};q=[0]
     for i in q:
      for j in A[i]-seen:seen.add(j);q.append(j)
     if len(q)!=NA+NB:continue
     C[NA,NB,E]+=1
     print(json.dumps([NA,NB,E,inside,star],separators=(',',':')))
print(C)
