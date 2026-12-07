"""Combined exact hybrid-pivot and outside-packing replays."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,runpy,subprocess,sys
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-twin-aggregate-energy/scripts/check.py'))
R=Q['S']
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'screen'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/check.cpp'),'-o',str(exe)],check=True)
    out=subprocess.check_output([str(exe)],input=''.join(' '.join(map(str,z))+'\n' for z in R),text=True)
    W=[tuple(map(int,s.split())) for s in out.splitlines()]
    assert all(len(z)==8 and z[5] in (0,1) for z in W)
    assert [z[:5] for z in W]==R
    A={z[:5] for z in W if z[5]}
    pack=Path(tmp)/'pack'
    subprocess.run(['g++','-std=c++17','-O2',str(P/'scripts/pack.cpp'),'-o',str(pack)],check=True)
    H={}
    for v in sorted({a+b for a,b,p,N,k in R}):
        raw=subprocess.check_output([sys.executable,'-BS',str(P/'scripts/options.py'),str(v)])
        H[v]=list(map(int,subprocess.check_output([str(pack)],input=raw).split()))
        assert len(H[v])==83*9*222*2
    B=set()
    for a,b,p,N,k in R:
        v=a+b
        ix=((83-v)*9+8-p)*222+221-N
        if int(10**6*F(a*b,v))+H[v][2*ix+int(a==2)]<=12*10**6:B.add((a,b,p,N,k))
S=sorted(A&B)
out=dict(input=len(R),hybrid_excluded=len(R)-len(A),outside_excluded=len(R)-len(B),combined_excluded=len(R)-len(S),remaining=len(S),
       base_sizes=[min(z[0]+z[1]for z in S),max(z[0]+z[1]for z in S)],
       remaining_by_smaller_side=dict(sorted((str(a),n)for a,n in Counter(z[0]for z in S).items())),
       remaining_sha256=sha256(json.dumps(S,separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: hybrid pivot and outside packing')
