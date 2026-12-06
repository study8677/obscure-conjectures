import json,sys
from collections import Counter
C=Counter()
for fn in ('even_q16_cpp.raw','odd_q16_shapes_fast.raw'):
 for l in open(fn):
  if not l.startswith('['):continue
  n,m,_=json.loads(l)[:3]
  E,S=json.loads(l)[-2:]
  I=[tuple(x)for x in E]+[(i,j)for j,mask in enumerate(S,n)for i in range(n)if mask>>i&1]
  d=[0]*(n+m)
  for i,j in I:d[i]+=1;d[j]+=1
  h=Counter(28-d[i]-d[j]for i,j in I)
  if h[20]<=12:C[h[18],h[14],h[20]]+=1
print('maxima',max(b for b,g,q in C),max(g for b,g,q in C))
print('b>21 or g>34:',sorted((b,g,q,n)for (b,g,q),n in C.items() if b>21 or g>34))
