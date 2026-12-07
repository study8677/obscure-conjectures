"""The degree-17 exclusion and its consequences for joint histograms."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json,runpy,subprocess
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-nonstar-degree-at-most16/scripts/check.py'))
R=Q['S']
def upper(e):
    ell=12-e
    return comb(14,2)+comb(e-1,2)+2*ell+min(ell,4)+ell*min(e-1,9)+comb(ell,2)
assert [e for e in range(1,13) if upper(e)>=169+e]==[1]
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=''.join(' '.join(map(str,z))+'\n' for z in R),text=True)
W=[tuple(map(int,s.split())) for s in out.splitlines()]
assert all(len(z)==8 and z[5] in (0,1) for z in W)
assert [z[:5] for z in W]==R
S=[z[:5] for z in W if z[5]]
gone=sorted(set(z[0] for z in R)-set(z[0] for z in S))
assert gone==[]
out=dict(input=len(R),excluded=len(R)-len(S),remaining=len(S),
         exclusions_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0]for z in W if not z[5]).items())),
         fully_eliminated_smaller_sides_this_step=gone,
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: four-positive-block mixed triangle caps')
