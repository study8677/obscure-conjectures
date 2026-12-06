import ast,gzip,hashlib,sys
from collections import Counter
from pathlib import Path
p=Path(sys.argv[1]);s=p.read_bytes()
s=gzip.decompress(s) if p.suffix=='.gz' else s
assert hashlib.sha256(s).hexdigest()==Path(sys.argv[2]).read_text().strip()
C=Counter(); H=[]
for line in s.decode().splitlines()[1:]:
 i,A,B=ast.literal_eval(line);a,b=dict(A),dict(B)
 g,e,q,h=a.get(14,0),a.get(18,0),a.get(20,0),max(b)
 assert e==4+g-2*q and a.get(16,0)==118+q-2*g
 if q==0:
  assert g==48 and h==13 and sorted(b)==[7,9,11,13]
  H.append(tuple(b[t]for t in (7,9,11,13)))
 elif q==5:assert h<=23
 else:
  assert q==19 and h<=17 and e<=2 and g<=36
  assert 34<=g<=36 and a.get(16,0)%11!=0
 C[q]+=1
assert C=={0:2,5:36,19:133}
assert sorted(H)==[(8,12,90,62),(8,13,88,63)]
print(sum(C.values()),sorted(C.items()))
