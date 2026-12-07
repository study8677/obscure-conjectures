"""Replay the 324 host cuts and check the small residual-dot calculations."""
from fractions import Fraction as F
from itertools import product
from math import comb
from pathlib import Path
import json,runpy
base=Path(__file__).resolve().parents[1]
prior=base.parent/'2026-12-07-order-324-42-43-no-three-mark'
Q=runpy.run_path(str(prior/'scripts/check.py'),run_name='__no_three_replay__')
rows=Q['Q']['few'];assert [23,115,15] in rows
out=[]
for s,N,k in rows:
    v=s+5
    q=F(4,v)
    c=1-F(10,v)
    D=F(36,5)-F(5*s,v)
    assert 2-q>1+q
    after=D-c*c/q
    anchor_cases=[]
    if after>=0:
        for x,y in product((0,1),repeat=2):
            m=F(x+y,2)
            z=F(x-y,2)
            dn=2-m*m/q-z*z
            charge=1-m*c/q
            assert dn<0 or charge*charge>after*dn
            anchor_cases.append([x,y,str(dn),str(charge)])
    low=k*s-N-136
    classes=(low+s//2-1)//(s//2)
    assert classes>=7
    for d in range(classes,45-s+1):
        for t in range(3,d+1):
            assert t-q*t*t/(1+q*d)>2
    out.append([s,N,k,str(after),classes,anchor_cases])
assert out==json.loads((base/'certificates/calculations.json').read_text())
assert 23>comb(5+2,2)
print('PASS: k=15 excluded by 23 two-distance points in dimension at most five; five cases remain')
