"""Full degree-nine row rank and already-saturated positive mode tests."""
from collections import Counter
from hashlib import sha256
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import json,runpy,subprocess
P=Path(__file__).resolve().parents[1]
assert F(2)-F(18,26)>1 and F(3)-F(32,26)>1 and F(2)-F(16,26)>1
assert (2-F(12,26))**2>(1+F(9,26))*F(16,26)
assert F(4)-F(32,20)>1 and F(5)-F(50,20)>1
assert (3-F(20,20))**2>F(16,20)*(F(25,20)-1)
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-negative-mark-demands/scripts/check.py'))
R=Q['S']
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=''.join(' '.join(map(str,z))+'\n' for z in R),text=True)
W=[tuple(map(int,s.split())) for s in out.splitlines()]
assert all(len(z)==8 and z[5] in (0,1) for z in W)
assert [z[:5] for z in W]==R
S=[z[:5] for z in W if z[5]]
out=dict(input=len(R),excluded=len(R)-len(S),remaining=len(S),
         exclusions_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0]for z in W if not z[5]).items())),
         remaining_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0]for z in S).items())),
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: near-full negative marks and repeated leaf bounds')
