from collections import Counter
from pathlib import Path
import ast,gzip,hashlib,sys
p=Path(sys.argv[1]);blob=p.read_bytes()
data=gzip.decompress(blob) if p.suffix=='.gz' else blob
assert hashlib.sha256(data).hexdigest()==Path(sys.argv[2]).read_text().strip()
C=Counter()
for l in data.decode().splitlines()[1:]:
    _,H,L=ast.literal_eval(l);a,b=dict(H),dict(L)
    q,g,k18=a.get(20,0),a.get(14,0),a.get(18,0)
    C[q]+=1
    assert k18==8+g-2*q and a.get(16,0)==114+q-2*g
    if q<=4:
        assert max(b)<=21
    else:
        assert q in (6,10,11,12) and g<=33 and k18<=21 and max(b)<=19
        assert b.get(15,0)<=8 and b.get(17,0)<=5 and b.get(19,0)<=1
        assert b.get(15,0)+b.get(17,0)+b.get(19,0)<=14
        assert b.get(17,0)+b.get(19,0)<=5
assert C=={1:289,2:92,6:1,10:749,11:190,12:4}
for q in (10,12):
    assert not [(u,w)for u in range(3)for w in (0,2)
                if 0<=13*u+12*w<=33 and (114+q-2*(13*u+12*w))%11==0]
print('1,325 residuals checked; 381 low-q and 944 final higher-q rows covered')
