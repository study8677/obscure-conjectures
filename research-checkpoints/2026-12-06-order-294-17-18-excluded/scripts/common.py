from pathlib import Path
import json
def read(pattern,key):
 out={}
 for p in sorted(Path('certificates').glob(pattern)):
  for l in p.read_text().splitlines():
   r=json.loads(l);w=key(r)
   assert w not in out and all(type(x) is int for x in r[-1])
   out[w]=r[-1]
 return out
def verify(A,b,r,y):
 A=list(A);b=list(b);m=len(A[0]);k=len(b)
 for i in range(r):
  A.extend((tuple(-int(x==i)for x in range(m)),tuple(int(x==i)for x in range(m))))
  b.extend((-21,49))
 assert len(y)==len(b) and min(y[k:])>=0
 assert sum(x*t for x,t in zip(y,b))<0
 assert all(sum(x*t for x,t in zip(y,col))>=0 for col in zip(*A))
