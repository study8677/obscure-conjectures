"""Replay the two-side census, then test packing with an additional three-side host."""
import json, runpy, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from hashlib import sha256

P = Path(__file__).resolve().parents[1]
R = runpy.run_path(str(P.parent / '2026-12-07-order-324-23-25-two-side-orbit-triangles/scripts/check.py'))['R']

def input_options(v):
    return subprocess.check_output([sys.executable, '-BS', str(P/'scripts/options.py'), str(v)])

keep = []
with TemporaryDirectory() as tmp:
    exe = Path(tmp) / 'pack'
    subprocess.run(['g++', '-std=c++17', '-O2', str(P/'scripts/pack.cpp'), '-o', str(exe)], check=True)
    tables = {}
    for a,b,p,N,k in R:
        assert a == 2
        v = a+b
        if v not in tables:
            tables[v] = list(map(int, subprocess.check_output([str(exe)], input=input_options(v)).split()))
        cost = int(10**6*Fraction(a*b,v))
        ix = ((83-v)*9 + 8-p)*222 + 221-N
        if cost + tables[v][ix] <= 12*10**6:
            keep.append((a,b,p,N,k))

out = dict(input=len(R), excluded=len(R)-len(keep), remaining=len(keep),
           remaining_sha256=sha256(json.dumps(sorted(keep),separators=(',',':')).encode()).hexdigest())
assert out == json.loads((P/'certificates/census.json').read_text())
print(out)
print('PASS: 344 more two-side tuples excluded by forced outside-host packing')
