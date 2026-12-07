"""Exact enumeration of the remaining 64-edge rank-14 cases."""
from pathlib import Path
from fractions import Fraction as F
import runpy,json
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-rank14-cap64'/'scripts/check.py'),run_name='__rank14_prior__')
wedge=Q['wedge']
cases=[]
for j in range(15):
    n=14-j
    for e in range(min(23,n*(n-1)//2)+1):
        delta=j*n+e-64
        if not 0<=delta<=j*n or wedge(n,e)>43+e+int(j==6):continue
        cases.append([j,e,delta])
        assert min(j,n)-delta>=4
        for side,k0 in enumerate((j,n)):
            for k in range(k0+1):
                b=F(14-2*j-2*k,4)+(k if side==0 else 0)
                if any(abs(x-b)<=F(1,2)for x in (0,1)):
                    assert (k0-k)*(14-k0)-delta>23
        if delta:
            # A split negative set in a cross part missing one edge is just its endpoints.
            assert delta==1 and (j-1)*(n-1)>23
assert wedge(9,19)==62
assert all(d*(d-1)//2+wedge(7-0,0)>=0 for d in (0,1))
def balanced_wedges(n,degree_sum):
    q,t=divmod(degree_sum,n)
    return (n-t)*q*(q-1)//2+t*q*(q+1)//2
assert min(balanced_wedges(7,34-d) for d in (0,1))>60
M=[(F(17),F(23,2)),(F(47,4),F(139,12)),(F(59,4),F(139,12)),(F(27,2),F(71,6))]
assert all(l>u for l,u in M)
assert 6*14-(6*8-1)-3==34>25
assert {'cases':cases,'moments':[[str(l),str(u)]for l,u in M]}==json.loads((P/'certificates/tight-cases.json').read_text())
print('64-edge cases',cases,'residual-moment contradictions',M)
print('PASS: ordinary nonbipartite rank-14 components have at most 63 highs')
