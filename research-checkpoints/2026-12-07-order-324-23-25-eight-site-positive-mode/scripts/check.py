"""Degree-eight extra mode on the exact capacity survivor census."""
import json,runpy,subprocess
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parents[1]
root=P.parent/'2026-12-07-order-324-23-25-neighbor-capacity'
Z=runpy.run_path(str(root/'scripts/check.py'))['S']
R=[tuple(z) for z in Z]
data=''.join(' '.join(map(str,z))+'\n' for z in R)
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=data,text=True)
W=[tuple(map(int,s.split())) for s in out.splitlines()]
assert all(len(z)==7 and z[5] in (0,1) for z in W)
assert [z[:5] for z in W]==R
S=[z[:5] for z in W if z[5]]
out=dict(input=len(R),excluded=len(R)-len(S),remaining=len(S),
         exclusions_by_smaller_side=dict(sorted((str(a),n) for a,n in Counter(z[0] for z in W if not z[5]).items())),
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: degree eight supplies an extra positive host mode')
