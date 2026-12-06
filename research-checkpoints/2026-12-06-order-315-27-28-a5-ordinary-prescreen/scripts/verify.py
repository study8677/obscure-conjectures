import json,sys
from ordinary_modes import model
from roster import res
def dot(x,y):return sum(a*b for a,b in zip(x,y))
cert={}
for line in open(sys.argv[1]):
 r,y=json.loads(line);r=tuple(r)
 assert r not in cert
 cert[r]=y
s=0
for r in res:
 if r not in cert:
  A,B,E,N=model(*r)
  print('OPEN',r,N)
  continue
 A,B,E,N=model(*r)
 pairs=cert.pop(r)
 if not N:assert not pairs
 else:
  y=[0]*len(B);seen=set()
  for i,v in pairs:
   assert type(i) is int and type(v) is int and 0<=i<len(B) and i not in seen
   assert i==0 or v>=0
   seen.add(i);y[i]=v
  assert dot(y,B)<0 and all(dot(y,c)>=0 for c in zip(*A))
 s+=1
assert not cert and len(res)==289 and s==226
print(f'ordinary modes={len(res)}; exact exclusions={s}; open={len(res)-s}',file=sys.stderr)
