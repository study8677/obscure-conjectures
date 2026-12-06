import ast,gzip,hashlib,sys
from collections import Counter
from pathlib import Path
p=Path(sys.argv[1]);s=p.read_bytes()
s=gzip.decompress(s)if p.suffix=='.gz' else s
assert hashlib.sha256(s).hexdigest()==Path(sys.argv[2]).read_text().strip()
def packing(q):
 S=set()
 for u in range(9):
  for w in (0,2,3,4,5,6,7,8,9):
   g=13*u+12*w;a16=119+q-2*g;b=3+g-2*q
   if g+q<=108 and a16>=0 and a16%11==0 and b>=0:S.add(g)
 return S
assert packing(14)=={39,50,61}
C=Counter();last=-1
for line in s.decode().splitlines()[1:]:
 i,A,B=ast.literal_eval(line);a,b=dict(A),dict(B)
 assert i>last;last=i
 g,e,q,h=a.get(14,0),a.get(18,0),a.get(20,0),max(b)
 assert e==3+g-2*q and a.get(16,0)==119+q-2*g and q+g<=108
 if q==14:
  assert h<=21 and 25<=g<=30 and g not in packing(q)
 else:
  assert q in (19,20) and h<=17
  assert 37<=g<=(41 if q==19 else 39) and a.get(16,0)%11!=0
 C[q]+=1
assert C=={14:448,19:421,20:158}
print(sum(C.values()),sorted(C.items()))
