from collections import Counter
from pathlib import Path
import ast,gzip,hashlib,sys
p=Path(sys.argv[1])
V=gzip.decompress(p.read_bytes()) if p.suffix=='.gz' else p.read_bytes()
assert hashlib.sha256(V).hexdigest()==Path(sys.argv[2]).read_text().strip()
C=Counter()
for row in V.decode().splitlines()[1:]:
    _,H,L=ast.literal_eval(row)
    h,l=dict(H),dict(L)
    q=h.get(20,0);g=h.get(14,0);b=h.get(18,0)
    C[q]+=1
    assert b==10+g-2*q and h.get(16,0)==112+q-2*g
    if q<=4:
        assert max(l)<=19 and l.get(19,0)<=1 and l.get(17,0)+l.get(19,0)<=5 and l.get(15,0)<=20
        assert q==0 or l.get(17,0)<=4
    else:
        assert 10<=q<=12 and max(l)<=17 and l.get(17,0)<=1 and l.get(15,0)<=6
        assert b<=13 and g<=23
assert C=={0:201,1:674,2:94,3:1,4:2,10:575,11:129,12:6}
for q in (10,12):
    P=sorted((g,u,w)for u in range(6)for w in (0,2,3,4,5)
             for g in [13*u+12*w] if g+q<=61 and (112+q-2*g)%11==0 and 10+g-2*q>=0)
    assert P==([(39,3,0),(50,2,2)] if q==10 else [])
print('all 1,682 residual tables covered; 710 in the final q=10–12 classes')
