import ast
from collections import Counter
from pathlib import Path
import gzip
import hashlib
import sys

path=Path(sys.argv[1])
data=gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes()
assert hashlib.sha256(data).hexdigest()==Path(sys.argv[2]).read_text().strip()
lines=data.decode().splitlines()[1:]
assert len(lines)==3525
D=Counter()
for ln in lines:
    _,H,L=ast.literal_eval(ln)
    a,b=dict(H),dict(L)
    q=a.get(20,0);g=a.get(14,0);k18=a.get(18,0)
    D[q]+=1
    assert k18==11+g-2*q and a.get(16,0)==111-2*g+q
    if q==0:
        assert g<=35 and max(b)<=19 and b.get(19,0)<=1 and b.get(17,0)<=3 and b.get(15,0)<=12
    elif q==1:
        assert g<=1 and k18<=10 and max(b)==19 and b[19]==1 and b.get(17,0)==0 and b.get(15,0)<=3
    elif 5<=q<=8:
        assert max(b)<=15 and b.get(15,0)<=19
    elif q==9:
        assert g<=18 and k18<=11 and max(b)<=15 and b.get(15,0)<=8
    elif q==10:
        assert 9<=g<=10 and k18<=1 and max(b)==13
    else:
        raise ValueError(q)
assert D=={0:165,1:3,5:1437,6:921,7:597,8:291,9:106,10:5}
assert not [(u,w) for u in range(5) for w in (0,2,3,4)
            if 13*u+12*w+9<=54 and (120-2*(13*u+12*w))%11==0]
print(f'{len(lines)} residual rows match completed classes, including all {D[9]} q=9 rows')
