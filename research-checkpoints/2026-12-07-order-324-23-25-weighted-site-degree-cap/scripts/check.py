"""Check the weighted site-degree cap and replay the exact 3-side modes under it."""
import json,runpy,sys,subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from fractions import Fraction as F

P=Path(__file__).resolve().parents[1]
old=P.parent/'2026-12-07-order-324-23-25-largest-host-screen'
sys.path.insert(0,str(old/'scripts'))
R=runpy.run_path(str(old/'scripts/check.py'),run_name='__host_replay__')['result']
T=[r for r in R if r[0]==3]
W=sorted({(b,N) for a,b,p,N,k in T})
assert all(17<=b<=61 and b<=N<=69 for b,N in W)

c,d=F(1,12),F(6,23)
assert 4-2*(11*c+12*d)+132*c*c+46*d*d == -F(13,276)
assert 2*d*(c-d)<0

def cap(v,level):
    threshold=15 if v<26 else 14
    return level if threshold<=level<=17 else threshold-1

C=Counter(a for a,b,p,N,k in R if 4<=a and p<=a and
          N>min(a*min(b,cap(a+b,k)),b*min(a,cap(a+b,27-k))))
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'modes'
    subprocess.run(['g++','-std=c++17','-O2',str(P/'scripts/modes.cpp'),'-o',str(exe)],check=True)
    def run(W):
        return {(b,N):mask for b,N,mask in (map(int,s.split()) for s in subprocess.check_output([str(exe)],input=''.join(f'{b} {N}\n' for b,N in W).encode()).splitlines())}
    D=run(W)
    assert run([(17,17),(17,51),(18,54)])=={(17,17):0,(17,51):1<<19,(18,54):0}
assert sorted(D)==W
S=[r for r in T if D[r[1],r[3]] & ((1<<r[2]) | (1<<(r[2]+4*(r[4]-13)) if 14<=r[4]<=17 else 0))]
out={'three_side_input':len(T),'three_side_remaining':len(S),'three_side_excluded':len(T)-len(S),
     'three_side_mode_counts':dict(sorted(Counter(str(r[2]) for r in S).items())),
     'other_sides_new_exclusions':dict(sorted((str(a),v)for a,v in C.items())),
     'other_sides_total_new_exclusions':sum(C.values())}
if sys.argv[1:]==['--report']:
    print(json.dumps(out,indent=2))
else:
    assert not sys.argv[1:] and out==json.loads((P/'certificates/census.json').read_text())
    print(out)
    print('PASS: weighted site-degree caps and exact three-side inertia')
