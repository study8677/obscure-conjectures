import ast,gzip,hashlib,sys
from collections import Counter
from pathlib import Path
p=Path(sys.argv[1]);s=p.read_bytes()
s=gzip.decompress(s)if p.suffix=='.gz' else s
assert hashlib.sha256(s).hexdigest()==Path(sys.argv[2]).read_text().strip()
C=Counter()
for l in s.decode().splitlines()[1:]:
 i,a,b=ast.literal_eval(l);q=dict(a).get(20,0);h=max(x for x,n in b)
 assert 1<=q<=4 and h<=23
 C[q]+=1
assert C=={1:255,2:25}
print(sum(C.values()),sorted(C.items()))
