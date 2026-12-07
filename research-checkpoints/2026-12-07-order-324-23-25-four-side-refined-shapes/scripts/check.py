"""Enumerate each four-site-side concrete shape under the refined local restrictions."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import base64,json,runpy,subprocess,sys,zlib
P=Path(__file__).resolve().parents[1]
C=P/'certificates';M=json.loads((C/'census.json').read_text())
raw=zlib.decompress(base64.b64decode((C/'input.b64').read_text().strip(),validate=True))
assert sha256(raw).hexdigest()==M['input_sha256']
R=[tuple(z)for z in json.loads(raw)]
assert R==sorted(set(R))
if sys.argv[1:]==['--check-input']:
    argv=sys.argv
    try:
        sys.argv=argv[:1]
        Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-three-side-orbit-complete/scripts/check.py'))
    finally:
        sys.argv=argv
    assert R==sorted(Q['S'])
else:
    assert not sys.argv[1:]
groups=defaultdict(list)
for a,b,p,N,k in R:
    if a==4:
        assert 16<=b<=53 and 3<=N-b<=38 and 0<=p<=4 and 0<=k<64
        groups[N-b].append((b,p,k))
bad=set()
with TemporaryDirectory()as tmp:
    exe=Path(tmp)/'check'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    for d,G in sorted(groups.items()):
        txt=subprocess.check_output([str(exe),str(d)],input=''.join(f'{b} {p} {k}\n' for b,p,k in G),text=True)
        W=[tuple(map(int,line.split()))for line in txt.splitlines()]
        assert [z[:3]for z in W]==G and all(z[3] in (0,1)for z in W)
        bad.update((4,b,p,b+d,k)for b,p,k,passed in W if not passed)
S=[z for z in R if z not in bad]
out=dict(input=len(R),tested=sum(map(len,groups.values())),excluded=len(bad),remaining=len(S),
         remaining_four_side=sum(z[0]==4 for z in S),
         remaining_sha256=sha256(json.dumps(S,separators=(',',':')).encode()).hexdigest())
assert out=={k:v for k,v in M.items()if k!='input_sha256'},out
print(out)
print('PASS: all four-site profiles screened by refined actual shapes')
