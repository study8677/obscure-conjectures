"""Replay the exact sparse four-site-side host-shape census."""
import json,runpy,subprocess,sys
from collections import defaultdict,Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

P=Path(__file__).resolve().parents[1]
R=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-critical-leaf-packing/scripts/check.py'))['S']
groups=defaultdict(list)
for a,b,p,N,k in R:
    if a==4 and N-b<=14:
        assert 3<=N-b<=14 and 16<=b<=53 and 0<=p<=4 and 0<=k<64
        groups[N-b].append((b,p,k))

with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'shape'
    subprocess.run(['g++','-std=c++17','-O3',str(P/'scripts/shapes.cpp'),'-o',str(exe)],check=True)
    def run(d,rows):
        p=subprocess.run([str(exe),str(d)],input=''.join(f'{b} {p} {k}\n' for b,p,k in rows),
                         capture_output=True,encoding='ascii',check=True)
        out=[tuple(map(int,s.split())) for s in p.stdout.splitlines()]
        assert [r[:3] for r in out]==rows and all(r[3] in (0,1) for r in out)
        return out
    fixtures=[(16,0,18),(16,4,18),(16,1,16)]
    assert [r[3] for r in run(3,fixtures)]==[1,0,1]
    dead=set()
    for d,G in sorted(groups.items()):
        dead.update((4,b,p,b+d,k) for b,p,k,good in run(d,G) if not good)

S=[r for r in R if r not in dead]
n=sum(map(len,groups.values()))
out=dict(input=len(R),four_side_input=sum(r[0]==4 for r in R),tested=n,excluded=len(dead),
         four_side_remaining=sum(r[0]==4 for r in S),remaining=len(S),
         exclusions_by_excess=dict(sorted((str(d),v) for d,v in Counter(r[3]-r[1] for r in dead).items())),
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: exact sparse four-site-side host shapes')
