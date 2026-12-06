from rank4_frame import problem,neighbor
from rank4_two import two_frame
from helpers import eval_box
from pathlib import Path
from collections import Counter
import gzip,json,hashlib,sys
p=Path(__file__).resolve().parents[1]/'certificates'
tag,rf=sys.argv[1:];cnt={'31-34':317,'32-33':3337}[tag]
m=json.loads((p/'replay-meta.json').read_text())[tag]
data={}
for f in sorted(p.glob('weights-'+tag+'-*.json.gz')):
    d=json.loads(gzip.decompress(f.read_bytes()));assert data.keys().isdisjoint(d);data.update(d)
raw=Path(rf).read_bytes()
assert hashlib.sha256(raw).hexdigest()==m['sha256']
ls=raw.decode('ascii').splitlines();assert len(ls)==cnt
used=set();counts=Counter()
for i,line in enumerate(ls):
    key=str(i);tp,*v=data[key];used.add(key);counts[tp]+=1
    _,S,A,ds,P=problem(tag,line)
    if tp=='frame':
        u,w=v[0];assert eval_box(P,u,w)>0
    elif tp=='neighbor':
        j,(u,w)=v;assert j in range(4)
        assert eval_box(neighbor(S,A,ds,P,j),u,w)>0
    else:
        assert tp=='two';sel,tests=v[0];assert 0<=sel[0]<sel[1]<4
        bs=set()
        for z in (0,1):
            a=two_frame(tag,line,sel,z)
            if a is None:continue
            u,w=tests[str(z)];bs.add(str(z))
            assert eval_box(a,u,w)>0
        assert bs==set(tests)
assert used==set(data) and counts==m['counts']
print(tag,sorted(counts.items()),'all surviving bases excluded exactly')
