import json,runpy,sys,subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
P=Path(__file__).resolve().parents[1]
old=P.parent/'2026-12-07-order-324-23-25-largest-host-screen'
sys.path.insert(0,str(old/'scripts'))
Q=runpy.run_path(str(old/'scripts/check.py'),run_name='__host_replay__')
T=[r for r in Q['result'] if r[0]==3]
W=sorted({(b,N) for a,b,p,N,k in T})
assert all(17<=b<=61 and b<=N<=69 for b,N in W)
with TemporaryDirectory() as tmp:
 exe=Path(tmp)/'modes'
 subprocess.run(['g++','-std=c++17','-O2',str(P/'scripts/modes.cpp'),'-o',str(exe)],check=True)
 def run(W):
  return {(b,N):mask for b,N,mask in (map(int,s.split()) for s in subprocess.check_output([str(exe)],input=''.join(f'{b} {N}\n' for b,N in W).encode()).splitlines())}
 D=run(W)
 assert run([(17,17),(17,51)])=={(17,17):0,(17,51):8}
assert sorted(D)==W
R=[r for r in T if D[r[1],r[3]]&(1<<r[2])]
out={'three_side_input':len(T),'three_side_remaining':len(R),'three_side_excluded':len(T)-len(R),'mode_counts':dict(sorted(Counter(str(r[2])for r in R).items()))}
if sys.argv[1:]==['--report']:
 print(json.dumps(out,indent=2))
else:
 assert not sys.argv[1:] and out==json.loads((P/'certificates/census.json').read_text())
 print(out)
 print('PASS: exact three-side signless inertia')
