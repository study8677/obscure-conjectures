from itertools import combinations,combinations_with_replacement
from collections import Counter
import json
C=Counter()
for NA in range(7,12):
 for NB in range(1,13-NA):
  for wB in combinations_with_replacement((7,9,11),NB):
   if max(wB)>NA:continue
   for wA in combinations_with_replacement((1,3,5),NA):
    diff=sum(wA)-sum(wB)
    if diff<2 or diff>28 or diff%2:continue
    e=diff//2
    if 5 not in wA or 3 not in wA:continue
    I=[(i,j)for i in range(NA)for j in range(i+1,NA)if (wA[i],wA[j])==(3,5)]
    for ins in combinations(I,e):
     inc=[0]*NA
     for i,j in ins:inc[i]+=1;inc[j]+=1
     rem=[a-z for a,z in zip(wA,inc)]
     if min(rem)<0 or max(rem)>NB:continue
     sets=[]
     for b in wB:
      opt=[i for i in range(NA)if rem[i]>0 and 8<=b+wA[i]<=14 and (wA[i],b) not in {(3,13),(5,9),(5,11)}]
      sets.append([sum(1<<i for i in S)for S in combinations(opt,b)])
     B=[]
     def go(j,q):
      if j==NB:
       if any(rem):return
       G=[set()for i in range(NA+NB)]
       for x,y in ins:G[x].add(y);G[y].add(x)
       for v,p in enumerate(B,NA):
        for u in range(NA):
         if p>>u&1:G[u].add(v);G[v].add(u)
       if not all(len(G[x]&G[y]) in (0,2)for x,y in ins):return
       seen={0};lst=[0]
       for i in lst:
        for j in G[i]-seen:seen.add(j);lst.append(j)
       if len(seen)!=NA+NB:return
       C[NA,NB,e,q]+=1
       print(json.dumps([NA,NB,e,wA,wB,ins,B],separators=(',',':')))
       return
      for mask in sets[j]:
       if j and wB[j]==wB[j-1] and mask<B[-1]:continue
       V=[i for i in range(NA)if mask>>i&1]
       if any(rem[i]<=0 for i in V):continue
       z=sum(wA[i]==1 for i in V) if wB[j]==7 else 0
       if q+z>14:continue
       for i in V:rem[i]-=1
       if max(rem)<=NB-j-1:
        B.append(mask);go(j+1,q+z);B.pop()
       for i in V:rem[i]+=1
     go(0,e)
print(C)
