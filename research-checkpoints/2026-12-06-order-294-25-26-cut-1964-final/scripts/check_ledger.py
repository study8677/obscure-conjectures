import ast,gzip,hashlib,sys
from collections import Counter
from pathlib import Path

def packing(q):
 S=set()
 for u in range(7):
  for w in (0,2,3,4,5,6,7):
   g=13*u+12*w;a=116+q-2*g;b=6+g-2*q
   if g+q<=88 and a>=0 and a%11==0 and b>=0:S.add((g,a,b))
 return sorted(S)
assert packing(14)==[(65,0,43)]
assert packing(15)==[(49,33,25),(60,11,36)]
assert packing(16)==[]
assert packing(17)==[(39,55,11),(50,33,22),(61,11,33)]
path=Path(sys.argv[1]);v=path.read_bytes();data=gzip.decompress(v) if path.suffix=='.gz' else v
assert hashlib.sha256(data).hexdigest()==Path(sys.argv[2]).read_text().strip()
n=0;prev=-1;C=Counter()
for line in data.decode().splitlines()[1:]:
 i,H,L=ast.literal_eval(line);a,b=dict(H),dict(L)
 assert i>prev;prev=i
 q,g,b18=a.get(20,0),a.get(14,0),a.get(18,0)
 assert b18==6+g-2*q and a.get(16,0)==116+q-2*g and g+q<=88
 h=max(b)
 if q==0:assert h<=23
 elif q in (10,11,13):assert h<=21
 else:
  assert 14<=q<=17 and h<=19
  assert all(c[0]!=g for c in packing(q))
 C[q]+=1
print(sum(C.values()),sorted(C.items()))
