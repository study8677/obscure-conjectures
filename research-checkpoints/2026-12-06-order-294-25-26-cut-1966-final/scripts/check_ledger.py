import ast,gzip,hashlib,sys
from collections import Counter
from pathlib import Path

def packing(q):
 S=set()
 for u in range(7):
  for w in (0,2,3,4,5,6):
   g=13*u+12*w; a16=115+q-2*g; b=7+g-2*q
   if g+q<=81 and a16>=0 and a16%11==0 and b>=0:S.add((g,a16,b))
 return sorted(S)
def R(x,y):return (x+y-1)//y
assert packing(10)==[(13,99,0),(24,77,11)]
assert 13+99>85 and 13+77>85
assert packing(12)==[(36,55,19)]
assert 20+55+5+R(19*9,16)>85
assert packing(13)==[]
assert packing(14)==[(26,77,5),(37,55,16),(48,33,27)]
assert 26+77>85
assert packing(15)==[(65,0,42)]
assert packing(16)==[(49,33,24),(60,11,35)]
assert all(g>28 for q in (15,16) for g,a16,b in packing(q))
path=Path(sys.argv[1]); string=gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes()
assert hashlib.sha256(string).hexdigest()==Path(sys.argv[2]).read_text().strip()
C=Counter(); last=-1
for row in string.decode().splitlines()[1:]:
 i,H,L=ast.literal_eval(row)
 assert i>last;last=i
 A,B=dict(H),dict(L)
 q,g,b=A.get(20,0),A.get(14,0),A.get(18,0)
 assert 7+g-2*q==b and A.get(16,0)==115+q-2*g
 h=max(B)
 if 5<=q<=9:
  assert h<=21 and (q,g) not in ((7,61),(9,62))
 elif 10<=q<=12:
  assert h<=19
 elif q==13:
  assert h<=19 and g<=28 and b<=6
 else:
  assert 14<=q<=16 and h<=17 and g<=28 and b<=6
 C[q]+=1
print(sum(C.values()),sorted(C.items()))
