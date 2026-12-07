"""Exact neighborhood-capacity replay; --check-input also rebuilds the upstream shapes."""
import base64,json,runpy,subprocess,sys,zlib
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parents[1]
C=P/'certificates'
M=json.loads((C/'census.json').read_text())
raw=zlib.decompress(base64.b64decode(''.join((C/f).read_text().strip() for f in M['parts']),validate=True))
assert sha256(raw).hexdigest()==M['input_sha256']
R=[tuple(z) for z in json.loads(raw)]
assert R==sorted(set(R))
if sys.argv[1:]==['--check-input']:
    root=P.parent/'2026-12-07-order-324-23-25-four-side-complete-shapes'
    S=runpy.run_path(str(root/'scripts/check.py'))['S']
    root=P.parent/'2026-12-07-order-324-23-25-weighted-triangle-edge-caps'
    bad=set(runpy.run_path(str(root/'scripts/check.py'))['bad'])
    assert R==sorted(z for z in S if z not in bad)
else:
    assert not sys.argv[1:]
data=''.join(' '.join(map(str,z))+'\n' for z in R)
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'check'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=data,text=True)
W=[tuple(map(int,s.split())) for s in out.splitlines()]
assert all(len(z)==7 and z[5] in (0,1) for z in W)
assert [z[:5] for z in W]==R
S=[z[:5] for z in W if z[5]]
N=dict(input=len(R),excluded=len(R)-len(S),remaining=len(S),partitions_examined=sum(z[6] for z in W),
       exclusions_by_smaller_side=dict(sorted((str(a),n) for a,n in Counter(z[0] for z in W if not z[5]).items())),
       remaining_sha256=sha256(json.dumps(S,separators=(',',':')).encode()).hexdigest())
assert N=={k:v for k,v in M.items() if k not in ('input_sha256','parts')}
print(N)
print('PASS: exact degree-partition neighbor-capacity screen')
