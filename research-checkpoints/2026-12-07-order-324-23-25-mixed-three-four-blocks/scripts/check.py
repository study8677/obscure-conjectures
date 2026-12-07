"""The degree-17 exclusion and its consequences for joint histograms."""
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import json,runpy,subprocess
P=Path(__file__).resolve().parents[1]
def older(name):
    return runpy.run_path(str(P.parent/f'2026-12-07-order-324-23-25-{name}/scripts/check.py'))
A=set(older('cap16-repacking')['S'])
B=set(older('four-positive-blocks')['S'])
R=sorted(A&B)
def upper(d,e):
    h=d+e-2
    ell=25-h
    c=18-d
    mixed=max(min(c*(d-1),3*f+2*t+ell-f-t)
       for f in range(min(ell,(d-1)//3)+1)
       for t in range(ell-f+1) if 2*t<=c*(d-1-3*f))
    return comb(d-1,2)+comb(e-1,2)+mixed+ell*min(e-1,9)+comb(ell,2)
for d in (14,16):
    assert [e for e in range(1,28-d) if upper(d,e)>=154+d+e]==[1]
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
out=dict(before_intersection=len(A),input=len(R),excluded=len(R)-len(S),remaining=len(S),
         exclusions_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0]for z in W if not z[5]).items())),
         fully_eliminated_smaller_sides_this_step=gone,
         base_sizes=[min(z[0]+z[1] for z in S),max(z[0]+z[1] for z in S)],
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: mixed three- and four-mark clique capacity')
