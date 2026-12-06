from ast import literal_eval
from collections import Counter
from pathlib import Path
import gzip,hashlib,sys
p=Path(sys.argv[1]);s=p.read_bytes();s=gzip.decompress(s)if p.suffix=='.gz' else s
assert hashlib.sha256(s).hexdigest()==Path(sys.argv[2]).read_text().strip()
H=(7,9,11,13);Q=[]
for l in s.decode().splitlines()[1:]:
 i,a,b=literal_eval(l);a,b=dict(a),dict(b)
 if a.get(20,0):continue
 assert a=={14:48,16:22,18:52} and tuple(sorted(b))==H
 Q.append(tuple(b[k]for k in H))
assert sorted(Q)==[(8,12,90,62),(8,13,88,63)]
print(len(Q),sorted(Q))
