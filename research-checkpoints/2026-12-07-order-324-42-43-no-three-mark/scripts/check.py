"""Exact trace-to-Rayleigh exclusion of the three-mark branch."""
from pathlib import Path
from fractions import Fraction as F
import json,runpy
base=Path(__file__).resolve().parents[1]
prev=base.parent/'2026-12-07-order-324-42-43-side-five-gauge-screen'
Q=runpy.run_path(str(prev/'scripts/check.py'),run_name='__host_replay__')
out=[]
for s,N,_ in Q['three']:
    D=F(36,5)-F(s+20,9)
    n=49-(s+5)
    trace=634-15*s
    m=trace-13*(n-1)
    ub=m*D
    outside=188-N
    assert n>0 and D>0 and m>=13 and ub<outside
    out.append([s,N,n,trace,m,str(D),str(ub),outside])
    print(s,N,'Rayleigh moment upper',ub,'outside-high lower',outside)
assert out==json.loads((base/'certificates/moment.json').read_text())
assert len(Q['few'])==6
print('PASS: no three-mark lows; six at-most-two-mark cases remain')
