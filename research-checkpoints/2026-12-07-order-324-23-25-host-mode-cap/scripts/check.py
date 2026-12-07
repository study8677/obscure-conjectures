"""Replay the largest-host census and enforce an exact one-side inertia bound."""
import json, runpy, sys
from collections import Counter
from pathlib import Path
P=Path(__file__).resolve().parents[1]
old=P.parent/'2026-12-07-order-324-23-25-largest-host-screen'
sys.path.insert(0,str(old/'scripts'))
Q=runpy.run_path(str(old/'scripts/check.py'),run_name='__host_replay__')
R=Q['result']
kill=Counter(a for a,b,p,N,k in R if 3<=a<=8 and p>a)
out={'original_census':len(R),'excluded_by_smaller_side':dict(sorted((str(a),x) for a,x in kill.items())),
     'excluded_total':sum(kill.values())}
cert=P/'certificates/census.json'
if sys.argv[1:] == ['--report']:
    print(json.dumps(out,indent=2))
else:
    assert not sys.argv[1:]
    assert out == json.loads(cert.read_text())
    print(out)
    print('PASS: positive-mode cap for smaller-side sizes 3 through 8')
