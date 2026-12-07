"""Search for compatible degree histograms with both exact mode bounds."""
import json,runpy,subprocess
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-eight-site-positive-mode/scripts/check.py'))
R=Q['S']
data=''.join(' '.join(map(str,z))+'\n' for z in R)
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=data,text=True)
W=[tuple(map(int,s.split())) for s in out.splitlines()]
assert all(len(z)==8 and z[5] in (0,1) for z in W)
assert [z[:5] for z in W]==R
S=[z[:5] for z in W if z[5]]
bad=Counter(z[0] for z in W if not z[5])
gone=sorted(set(z[0] for z in R)-set(z[0] for z in S))
assert gone==[9] and not any(z[0] in (8,9) for z in S)
out=dict(input=len(R),excluded=len(R)-len(S),remaining=len(S),
         exclusions_by_smaller_side=dict(sorted((str(a),n)for a,n in bad.items())),
         fully_eliminated_smaller_sides_this_step=gone,
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: joint degree histograms exclude all nine-site-side profiles')
