from itertools import product
from pathlib import Path
import json,sys
base=Path(__file__).resolve().parents[1]/'certificates'
f=sys.argv[1];sys.argv=['x','308-18-19']
from verify import Problem
rows=Path(f).read_text().splitlines()
assert len(rows)==14
P=Problem(list(map(int,rows[4].split())))
B=[(1,1,1),(1,-1,-1),(-1,1,-1)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
assert [dot(x,y)for x in B for y in B]==[3,-1,-1,-1,3,-1,-1,-1,3]
def code(p):return tuple(dot(x,p)for x in B)
hi=list(product((-1,1),repeat=3))
lo=[tuple(v if i==j else 0 for i in range(3)) for j,v in product(range(3),(-1,1))]
assert {P.z[i] for i,d in enumerate(P.degs) if d==18}==set(map(code,lo))
assert {P.z[i] for i,d in enumerate(P.degs) if d==19}==set(map(code,hi))
classes=sorted({(x*y,x*z,y*z)for x,y,z in hi})
assert len(classes)==4 and all(sum(a*b for a,b in zip(x,y))==-1 for x,y in product(classes,repeat=2) if x!=y)
assert 206%4
out={'gram_basis_index':5,'opposite_cube_class_vectors':classes,'high_population':206,'required_class_size':'103/2'}
print(json.dumps(out,sort_keys=True,indent=2))
if (base/'cube.json').exists():assert json.loads(json.dumps(out))==json.loads((base/'cube.json').read_text())
