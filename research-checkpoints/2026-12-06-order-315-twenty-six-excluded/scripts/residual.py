from pathlib import Path
import json,sys
base=Path(__file__).resolve().parents[1]/'certificates'
basis=Path(sys.argv[1]).read_text().splitlines()
sys.argv=['x','315-67-68-a12']
from verify import Problem
p=Problem(list(map(int,basis[514].split())))
assert len(p.A)==31 and not p.bad_basis
q=256
b=[0,128,8,232,0,247,244,248,253,240,0]
dot=lambda x:sum(u*v for u,v in zip(x,b))
assert all(dot(a)%q==0 for a in p.A)
assert dot(p.b)%q==128
n,d,h,H,a,B,C=315,101,102,309,15,84,105
z=B*C//n;assert z*n==B*C
D=lambda x:x*x+x-(B+C)*x+B*C-z
assert (D(d),D(h))==(5,20)
assert (2*a)%2==0 and (2*a)%4==2 and 2*H>(n-H)*d
out={'rank_three_basis_index':515,'modulus':q,'modular_weights':b,'target_residue':dot(p.b)%q,
     'rank_one_needed_incidence':2*H,'rank_one_low_capacity':(n-H)*d}
print(json.dumps(out,sort_keys=True,indent=2))
if (base/'residual.json').exists():assert out==json.loads((base/'residual.json').read_text())
