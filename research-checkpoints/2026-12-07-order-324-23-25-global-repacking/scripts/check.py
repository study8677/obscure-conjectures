"""Rebuild all surviving profiles and apply the universal caps in the outside packing."""
import json,subprocess,sys,runpy
from pathlib import Path
from fractions import Fraction as F
from tempfile import TemporaryDirectory
from hashlib import sha256
from collections import Counter

P=Path(__file__).resolve().parents[1]
def older(s):
    return runpy.run_path(str(P.parent/f'2026-12-07-order-324-23-25-{s}/scripts/check.py'))

X=older('weighted-site-degree-cap')
R=[(a,b,p,N,k) for a,b,p,N,k in X['R'] if a>=4 and p<=a and
   N<=min(a*min(b,X['cap'](a+b,k)),b*min(a,X['cap'](a+b,27-k)))]
R+=X['S']+older('two-side-no-eleven-clique')['out']

def digest(rows):
    return sha256(json.dumps(sorted(rows),separators=(',',':')).encode()).hexdigest()

B={}
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'pack'
    subprocess.run(['g++','-std=c++17','-O2',str(P/'scripts/pack.cpp'),'-o',str(exe)],check=True)
    for v in sorted({a+b for a,b,p,N,k in R}):
        inp=subprocess.check_output([sys.executable,'-BS',str(P/'scripts/options.py'),str(v)])
        x=list(map(int,subprocess.check_output([str(exe)],input=inp).split()))
        assert len(x)==83*9*222*2
        B[v]=x

S=[]
for a,b,p,N,k in R:
    v=a+b
    ix=((83-v)*9+8-p)*222+221-N
    if int(10**6*F(a*b,v))+B[v][2*ix+int(a==2)]<=12*10**6:
        S.append((a,b,p,N,k))

C=dict(input=len(R),remaining=len(S),excluded=len(R)-len(S),
       base_sizes=[min(x[0]+x[1] for x in S),max(x[0]+x[1] for x in S)],
       smaller_sides=[min(x[0] for x in S),max(x[0] for x in S)],
       survivors_by_smaller_side=dict(sorted(Counter(str(a) for a,b,p,N,k in S).items())),
       remaining_sha256=digest(S))
assert C==json.loads((P/'certificates/census.json').read_text())
print(C)
print('PASS: universal host caps in the exact outside packing')
