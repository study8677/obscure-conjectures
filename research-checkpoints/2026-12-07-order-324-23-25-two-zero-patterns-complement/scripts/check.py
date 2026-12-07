"""Full degree-nine row rank and already-saturated positive mode tests."""
from collections import Counter
from hashlib import sha256
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json,runpy,subprocess
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-hybrid-pivot-packing/scripts/check.py'))
R=Q['S']
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=''.join(' '.join(map(str,z))+'\n' for z in R),text=True)
W=[tuple(map(int,s.split())) for s in out.splitlines()]
assert all(len(z)==8 and z[5] in (0,1) for z in W)
assert [z[:5] for z in W]==R
A=[z[:5] for z in W if z[5]]
def comp(a,b,p,N,k):
    if a<11 or b<11:return False
    v=a+b
    m=a*b-N
    t=min(max(c,(v+1)//2-(m-v+c)) for c in range(1,v+1) if m>=v-c)
    return p<t-1
S=[z for z in A if not comp(*z)]
out=dict(input=len(R),two_zero_excluded=len(R)-len(A),complement_excluded=len(A)-len(S),remaining=len(S),
       remaining_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0]for z in S).items())),
       remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: two-zero patterns and the sparse bipartite complement')
