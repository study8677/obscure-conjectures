import ast,sys
from pathlib import Path
rows=Path(sys.argv[1]).read_text().splitlines()
assert len(rows)==8
if len(sys.argv)==3:
    full=[l.rstrip('\n') for l in Path(sys.argv[2]).open() if '(20, 15)' in l]
    assert rows==full
for l in rows:
    H,L,*_=ast.literal_eval(l)
    h,b=dict(H),dict(L)
    assert h=={14:21,16:86,20:15} and max(b)==13
    assert sum(h.values())==122 and sum(b.values())==172
    assert sum(k*n for k,n in H)==sum(k*n for k,n in L)==1970
print('eight q=15 rows verified')
