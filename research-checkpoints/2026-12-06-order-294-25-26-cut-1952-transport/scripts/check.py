import ast,hashlib,sys
from pathlib import Path
from packing_varint import read_rows
from transport import check
assert sys.argv[1]=='1952'
ledger,digest,certs,out=map(Path,sys.argv[2:])
x=ledger.read_bytes()
assert hashlib.sha256(x).hexdigest()==digest.read_text().strip()
L=list(read_rows(b''.join(p.read_bytes()for p in sorted(certs.glob('dual-*.xzpart')))))
assert all(i<j for (i,_),(j,_) in zip(L,L[1:]))
C=dict(L)
rows=x.splitlines(keepends=True)
assert len(rows)==4434
with out.open('wb') as f:
 for i,line in enumerate(rows):
    a,b,*_=ast.literal_eval(line.decode().split(' ',1)[1])
    assert dict(a)=={14:61,18:61} and max(dict(b))<=17
    if i in C:assert check(a,b,C.pop(i))<0
    else:f.write(line)
assert not C
print(f'{len(L)} exact transport exclusions; {len(rows)-len(L)} remain.')
