"""Exact degree-sequence triangle screen for the 63-edge rank-14 patterns."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
import json,runpy
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-rank14-cap63'/'scripts/check.py'),run_name='__rank14_cap63__')
wedge=Q['wedge']
cases=[]
for j in range(15):
    n=14-j
    for e in range(min(23,n*(n-1)//2)+1):
        delta=j*n+e-63
        if not 0<=delta<=j*n or wedge(n,e)>43+e+int(j==6):continue
        cases.append([j,e,delta]);assert min(j,n)-delta>=4
        for side,r in enumerate((j,n)):
            for k in range(r+1):
                dot=F(14-2*j-2*k,4)+(k if side==0 else 0)
                if any(abs(bit-dot)<=F(1,2)for bit in (0,1)):
                    assert (r-k)*(14-r)-delta>23
        for a in range(1,j+1):
            for b in range(1,n+1):
                if a*b<=delta:assert (j-a)*(n-b)-delta>23
assert 36+2-3*2>25
assert F(25-2,2)+F(1,2)>F(23,2)
assert F(55,4)>F(139,12)
best=None
for ds in combinations_with_replacement(range(8),8):
    if sum(ds)!=32:continue
    W=sum(d*(d-1)//2 for d in ds)
    if W>59:continue
    bag=[ds[i]+ds[j]for i,j in combinations(range(8),2)for _ in range(3)]
    bag.extend(sum(ds[i]for i in a)for a in combinations(range(8),3))
    bag.sort()
    margin=W+min(sum(bag[:7]),ds[0]+sum(bag[:6]))-59
    assert margin>0
    best=margin if best is None else min(best,margin)
assert {'cases':cases,'triangle_screen_minimum_margin':best,'rank14_bound':62}==json.loads((P/'certificates/census.json').read_text())
print('63-edge cases',cases)
print('PASS: ordinary nonbipartite rank-14 cap 62; hard triangle branch margin',best)
