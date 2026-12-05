from collections import Counter
from itertools import combinations,product
from root_data import root_data,matvec,dot
import sys
A,scale,H,roots=root_data(7)
counts=Counter()
for line in open(sys.argv[1]):
 row=list(map(int,line.split()))
 assert row[0]==7
 k=row[1:8]
 num=row[8]
 slice_=[v for v in roots if 7<=dot(k,v)<=9]
 vs=[matvec(A,r) for r in slice_]
 levels=[dot(k,r) for r in slice_]
 pos=[sum(1<<j for j,v in enumerate(vs) if dot(r,v)==1) for r in slice_]
 neg=[sum(1<<j for j,v in enumerate(vs) if dot(r,v)<0) for r in slice_]
 allbits=(1<<len(slice_))-1
 pools=[[j for j,t in enumerate(levels) if t==u] for u in (7,8,9)]
 for z in range(num):
  quota=row[9+z*3:12+z*3]
  groups=[list(combinations(P,len(P)-q)) for P,q in zip(pools,quota)]
  n=sum(quota)
  tried=ok=0
  for deleted in product(*groups):
   m=allbits^sum(1<<i for g in deleted for i in g)
   tried+=1
   bits=m
   while bits:
    bit=bits&-bits
    i=bit.bit_length()-1
    if (m&neg[i]) or (m&pos[i]).bit_count()!=2*levels[i]-2:break
    bits^=bit
   else:ok+=1
  if ok:counts[n]+=ok
  print(k,quota,len(slice_),tried,ok)
print('E7 population counts:',dict(sorted(counts.items())))
