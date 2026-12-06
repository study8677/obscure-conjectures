from pathlib import Path
from core import rosters,build,gap
import json

data=json.loads((Path(__file__).resolve().parents[1]/'certificates'/'weights.json').read_text())
assert len(list(rosters()))==45
target=[ds for ds in rosters() if 9 in ds]
assert len(target)==15 and set(data)=={','.join(map(str,ds)) for ds in target}
total=0; margins=[]
for ds in target:
    names,K,T,patterns=build(ds)
    u,v=data[','.join(map(str,ds))]
    assert all(type(a) is int for a in u+v)
    distance=gap(K,T,patterns,u,v)
    assert distance>0
    total+=len(patterns);margins.append(distance)
    print(f'{ds}: mark groups={len(K)}; masks={len(patterns)}; certificate margin={distance}')
print(f'all {len(data)} rosters containing degree nine excluded; {total} exact masks; minimum margin {min(margins)}')
