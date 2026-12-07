"""Exact balanced wedge and residual moment arithmetic for the rank-14 bound."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
def wedge(n,e):
    if not n:
        assert not e
        return 0
    q,t=divmod(2*e,n)
    return (n-t)*q*(q-1)//2+t*q*(q+1)//2
out=[]
for j in range(15):
    n=14-j
    e=max(e for e in range(min(23,comb(n,2))+1)if wedge(n,e)<=43+e+int(j==6))
    m=j*n+e
    out.append(m)
    if m>=65:assert (j,e,m)in ((6,17,65),(7,16,65))
# A second half-integral low has all its negative sites in one part.
# With larger negative support its component dot differs by too much
# from a permitted bit, even with a residual correction of magnitude 1/2.
for j in (6,7):
    n=14-j
    for side,size in ((0,j),(1,n)):
        for k in range(size+1):
            dot=F(14-2*j-2*k,4)+(k if side==0 else 0)
            if not any(abs(bit-dot)<=F(1,2)for bit in (0,1)):continue
            assert (size-k)*(14-size)>23
assert 6*(14-8)==36>25
res=[]
for j,lower in ((6,F(47,4)),(7,F(27,2))):
    delta=1-F(14-2*j,4)
    upper=F(23,2)+delta*delta/3
    assert lower>upper
    res.append([str(lower),str(upper)])
assert {'max_edges_by_negative_count':out,'rank14_bound':64,'residual':res}==json.loads((Path(__file__).resolve().parents[1]/'certificates/census.json').read_text())
print('PASS: ordinary nonbipartite rank-14 high components have at most 64 vertices')
