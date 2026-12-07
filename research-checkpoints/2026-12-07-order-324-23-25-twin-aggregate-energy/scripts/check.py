"""Full degree-nine row rank and already-saturated positive mode tests."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,runpy,subprocess
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-aggregate-mode-contrasts/scripts/check.py'))
R=Q['S']
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=''.join(' '.join(map(str,z))+'\n' for z in R),text=True)
W=[tuple(map(int,s.split())) for s in out.splitlines()]
assert all(len(z)==8 and z[5] in (0,1) for z in W)
assert [z[:5] for z in W]==R
S=[z[:5] for z in W if z[5]]
assert not any(a>=10 and p==1 for a,b,p,N,k in S)
out=dict(input=len(R),excluded=len(R)-len(S),remaining=len(S),
         excluded_profiles=sorted(list(z[:5])for z in W if not z[5]),
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: no single-mode profile with a ten- or eleven-site smaller side remains')
