"""Exact rank-15 moments, E7 dual census, and capped-base packing."""
from fractions import Fraction as F
from itertools import product,combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys,runpy
P=Path(__file__).resolve().parents[1]
Q=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-rank14-cap62'/'scripts/check.py'),run_name='__rank14_cap62__')
wedge=Q['wedge']
cases=[]
for j in range(16):
    n=15-j
    e=max(e for e in range(min(23,n*(n-1)//2)+1)if wedge(n,e)<=43+e)
    if j*n+e>=73:
        cases.append((j,e));assert j*n+e==73
        for side,l in enumerate((j,n)):
            for k in range(l+1):
                d=F(15-2*j-2*k,4)+(k if side==0 else 0)
                if any(abs(bit-d)<=F(1,4)for bit in (0,1)):
                    assert (l-k)*(15-l)>23
assert cases==[(6,19),(7,17)]
assert F(30,4)>F(23,4)+F(1,16)/3
assert F(20,2)+F(1,16)>F(23,4)+F(9,16)/3
# Work at twice the ordinary coordinates for both roots and duals.
E=set()
for i,j in combinations(range(8),2):
    for a,b in product((-2,2),repeat=2):
        z=[0]*8;z[i]=a;z[j]=b
        if sum(z[6:])==0:E.add(tuple(z))
for z in product((-1,1),repeat=8):
    if z.count(-1)%2==0 and sum(z[6:])==0:E.add(z)
D=[]
for A in ([tuple(2*sg if i==j else 0 for i in range(6))for j in range(6)for sg in (-1,1)]
          +list(product((-1,1),repeat=6))):
    for t in (-1,0,1):
        z=tuple(A)+(t,-t)
        if sum(x*x for x in z)<8 and (-z[0]+sum(z[1:6])+2*t)%4==0:
            D.append(z)
assert len(D)==len(set(D))
assert all(sum(x*x for x in z)==6 for z in D)
sizes=sorted({sum(sum(x*y for x,y in zip(a,z,strict=True))==4 for a in E)for z in D})
with TemporaryDirectory()as root:
    exe=Path(root)/'pack'
    subprocess.run(['g++','-std=c++17','-O2',str(P/'scripts/pack.cpp'),'-o',str(exe)],check=True)
    source=subprocess.check_output([sys.executable,'-BS',str(P/'scripts/options.py'),'19'])
    count,value=map(int,subprocess.check_output([str(exe)],input=source).split())
M={'E7_roots':len(E),'nonzero_dual_norm_below_2':len(D),'root_slice_sizes':sizes,
   'rank15_bound':72,'largest_bipartite_base_forbidden':19,'rounded_minimum_cost':value,'pareto_options':count}
assert M==json.loads((P/'certificates/census.json').read_text())
assert value>12000000
print(M)
print('PASS: an ordinary nonstar bipartite base on at least 20 sites is forced')
