from model import problem,neighbor
from helpers import eval_box
from pathlib import Path
from collections import Counter
import gzip,json,hashlib,sys
p=Path(__file__).resolve().parents[1]/'certificates'
data={}
for f in sorted(p.glob('weights-*.json.gz')):
    d=json.loads(gzip.decompress(f.read_bytes()));assert data.keys().isdisjoint(d);data.update(d)
m=json.loads((p/'replay-meta.json').read_text())
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()==m['sha256']
ls=raw.decode('ascii').splitlines();assert len(ls)==3002
used=set();counts=Counter()
for i,line in enumerate(ls):
    key=str(i);tp,*v=data[key];used.add(key);counts[tp]+=1
    _,S,A,ds,P=problem('31-33',line)
    if tp=='frame':
        u,w=v[0];assert eval_box(P,u,w)>0
    else:
        assert tp=='neighbor'
        j,(u,w)=v;assert j in range(4)
        assert eval_box(neighbor(S,A,ds,P,j),u,w)>0
assert used==set(data) and counts==m['counts']
print('31/33',sorted(counts.items()),'all surviving bases excluded exactly')
