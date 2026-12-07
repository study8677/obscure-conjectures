"""Exact four-side shape census, with a rank bound for larger sides."""
import json,runpy,subprocess
from collections import defaultdict,Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-nine-site-mode-rank/scripts/check.py'))
R=Q['R']
D=set(Q['bad'])
groups=defaultdict(list)
for a,b,p,N,k in R:
    if a==4 and (a,b,p,N,k) not in D:
        assert 3<=N-b<=51 and 16<=b<=53 and 0<=p<=4 and 0<=k<64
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

def cap(a,b,p,k,E):
    d=min(b,Q['cap'](a+b,k))
    return max((j*d+9*q+8*(a-j-q) for H in range(min(b,E//8)+1)
          for j in range(min(a,p)+1) for q in range(a-j+1)
          if (q==0 or p>j or H>=9)
          and max(0,j+q-p)*max(0,9-H)<=E-8*H),default=0)

extra={z for z in R for a,b,p,N,k in (z,) if a>=9 and
       N>min(cap(a,b,p,k,N-b),cap(b,a,p,27-k,N-a))}
S=[r for r in R if r not in D and r not in dead and r not in extra]
out=dict(input=len(R),prior_rank_removed=len(D),four_side_tested=sum(map(len,groups.values())),
         four_side_new_exclusions=len(dead),four_side_remaining=sum(r[0]==4 for r in S),
         larger_side_new_exclusions=len(extra),remaining=len(S),
         remaining_by_smaller_side=dict(sorted((str(a),v) for a,v in Counter(r[0] for r in S).items())),
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: all four-side profiles tested and larger-side degree-nine rank cuts')
