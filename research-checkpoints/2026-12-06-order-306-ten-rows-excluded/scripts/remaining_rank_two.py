import json,sys
from pathlib import Path
from itertools import combinations
base=Path(__file__).resolve().parents[1]/'certificates'
basispath=sys.argv[1]
sys.argv=['x','306-62-63']
from verify import Problem
rows=Path(basispath).read_text().splitlines()
assert len(rows)==4
seq=list(map(int,rows[0].split()))
assert seq[:4]==[16,-8,-8,16]
P=Problem(seq)
groups=[]
unused={i for i,d in enumerate(P.degs) if d==62}
while unused:
    seen={unused.pop()}
    while (new:={j for j in unused if any(P.mode[i][j] for i in seen)}):
        seen|=new;unused-=new
    groups.append(sorted(seen))
assert sorted(map(len,groups))==[4,4,4]
assert {P.z[i] for i,d in enumerate(P.degs) if d==63}=={(16,-8),(-16,8),(-8,16),(8,-16),(8,8),(-8,-8)}
viable=0;compositions=0
for I in groups:
 for xs in combinations(range(15),3):
    t=(xs[0],xs[1]-xs[0]-1,xs[2]-xs[1]-1,14-xs[2])
    assert sum(t)==12
    compositions+=1
    X,Y,Z=[sum(m*f(*P.z[i]) for i,m in zip(I,t)) for f in (lambda x,y:x*x,lambda x,y:y*y,lambda x,y:x*y)]
    tests=[2394*16-X-64*294,2394*16-Y-64*294,-2394*8-Z+128*294]
    if all(x%192==0 for x in tests):viable+=1
assert viable==0 and compositions==1365
out={'low_compatibility_groups':groups,'low_multisets_tested':compositions,'integer_high_second_moment_patterns':viable}
print(json.dumps(out,sort_keys=True,indent=2))
if (base/'rank-two-residual.json').exists():
    assert out==json.loads((base/'rank-two-residual.json').read_text())
