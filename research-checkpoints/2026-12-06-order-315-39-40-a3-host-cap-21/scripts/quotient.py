from itertools import combinations
import sys
seen=set()
for line in sys.stdin:
 n,w=map(int,line.split())
 if (n,w) in seen:continue
 pairs=list(combinations(range(n),2))
 loc={p:i for i,p in enumerate(pairs)}
 d=[0]*n
 for i,(a,b) in enumerate(pairs):
  if w>>i&1:d[a]+=1;d[b]+=1
 sw=[]
 for i in range(n-1):
  if d[i]!=d[i+1]:continue
  sigma=list(range(n));sigma[i],sigma[i+1]=i+1,i
  sw.append([1<<loc[tuple(sorted((sigma[a],sigma[b])))] for a,b in pairs])
 todo=[w];seen.add((n,w))
 for x in todo:
  for trans in sw:
   y=0;z=x
   while z:
    q=z&-z;z-=q;y|=trans[q.bit_length()-1]
   if (n,y) not in seen:seen.add((n,y));todo.append(y)
 print(n,w)
