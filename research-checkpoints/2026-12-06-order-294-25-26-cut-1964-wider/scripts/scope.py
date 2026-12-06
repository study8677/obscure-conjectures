import ast,gzip,hashlib,sys
from collections import Counter
from pathlib import Path
p=Path(sys.argv[1])
v=p.read_bytes()
v=gzip.decompress(v) if p.suffix=='.gz' else v
assert hashlib.sha256(v).hexdigest()==Path(sys.argv[2]).read_text().strip()
C=Counter();n=0
for l in v.decode().splitlines()[1:]:
 i,a,b=ast.literal_eval(l);n+=1
 q=dict(a).get(20,0);h=max(k for k,n in b)
 if (q==0 and h<=23) or (10<=q<=13 and h<=21):C[q]+=1
assert n==8178 and C=={0:63,10:197,11:3,13:5763}
print(n,sum(C.values()),n-sum(C.values()),sorted(C.items()))
