"""Enumerate each four-site-side concrete shape under the refined local restrictions."""
from collections import Counter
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
        Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-four-side-refined-shapes/scripts/check.py'))
    finally:
        sys.argv=argv
    assert R==sorted(Q['S'])
else:
    assert not sys.argv[1:]
with TemporaryDirectory()as tmp:
    exe=Path(tmp)/'check'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    txt=subprocess.check_output([str(exe)],input=''.join(' '.join(map(str,z))+'\n' for z in R),text=True)
    W=[tuple(map(int,line.split()))for line in txt.splitlines()]
    assert [z[:5]for z in W]==R and all(len(z)==8 and z[5] in (0,1) for z in W)
S=[z[:5]for z in W if z[5]]
out=dict(input=len(R),excluded=len(R)-len(S),
         exclusions_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0]for z in W if not z[5]).items())),
         remaining=len(S),remaining_sha256=sha256(json.dumps(S,separators=(',',':')).encode()).hexdigest())
assert out=={k:v for k,v in M.items()if k!='input_sha256'},out
print(out)
print('PASS: tight weighted incidence tests for one or two positive sites')
