from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from core import topologies,build,gap
import json

def small_arithmetic():
    # At a 9-host, the total over its same-host groups is fixed by P equality.
    assert 22+8-(9-2)==23
    assert 9*28==252 and 9*8*23==1656
    permitted=[f for f in range(249) if (252-9*f)>=0 and 72*f<=1656<=72*f+2*(252-9*f)]
    assert permitted==[22,23]
    assert (9-1)*(32-9)+2*29-(88-3*28)==238
    assert max(17*f+2*(252-9*f) for f in permitted)<9*(238-8*23)==486
    # For all-nine cases m=5,6,8, y=-1 means u>=3 and at least one negative.
    for m,t in ((5,15),(6,18),(8,24)):
        n=m+t
        assert min(z-F(z*z,n) for z in range(4,m+t-9))>3
        allowed=[]
        for u in range(m):
            for p in range(t+1):
                if p and m-u<3:continue
                q=u+p-F((u-p)**2,n)+(1-F(t*u+m*p,n))**2/(8-F(m*t,n))
                if q<=3:allowed.append((u,p))
        assert all(u<=3 and p<=3 and (u<3 or p==0) for u,p in allowed)
    assert (3-F(9,22))+(1-F(51,22))**2/(8-F(85,22))>3
    assert min(z-F(z*z,22) for z in range(4,13))>3
    assert min(f-F(f*f,22) for f in range(4,18))>3
    assert (11-1)*(32-11)+2*29-(88-3*26)==258 and 4*26<258
    counts=[]
    for m in (3,4,5,6):
        options=[]
        for ds in combinations_with_replacement((9,11),m):
            E=sum(ds)
            if 9 in ds and E%3==0 and E<=61 and max(ds)<=E//3:
                options.append(ds)
        counts.append(len(options))
    assert counts==[1,2,2,2]
    print('nonwhole (9,11)-only roster counts for m=3,4,5,6:',counts)
    print('analytic: all-nine m=5,6,8 and five-host mixed excluded')

small_arithmetic()
data=json.loads((Path(__file__).resolve().parents[1]/'certificates'/'weights.json').read_text())
shapes=list(topologies())
assert len(shapes)==18 and set(data)=={str(s) for s in shapes}
stored=0; margins=[]
for shape in shapes:
    names,K,T,patterns=build(shape)
    u,v=data[str(shape)]
    assert all(type(a) is int for a in u+v)
    d=gap(K,T,patterns,u,v)
    assert d>0
    stored+=len(patterns);margins.append(d)
    print(f'{shape}: exact masks={len(patterns)}; margin={d}')
print(f'all {len(shapes)} six-host mixed bases excluded; {stored} masks; minimum margin {min(margins)}')

mixed_whole=[d for d in combinations_with_replacement((9,11,13,15),6)
             if d[0]==9 and sum(d)==72]
assert len(mixed_whole)==6
assert [d for d in mixed_whole if d.count(9)>=2 and (d.count(11) or d.count(9)>2)]==[
        (9,9,9,15,15,15),(9,9,11,13,15,15)]
assert min(z-F(z*z,30) for z in range(4,21))>3
assert (3-F(9,30))+(1-F(72,30))**2/(8-F(144,30))>3
assert min(3+p-F((3-p)**2,30) for p in range(1,25))>3
assert min(p-F(p*p,30) for p in range(4,25))>3
print('whole mixed: only one connected roster survives local nine-host incidence; its eleven-host triangles contradict 104 < 258')
print('no pure degree-three component can contain a nine-host')
# Whole pure-three case, six larger hosts with no nine degree.
roster6=[d for d in combinations_with_replacement((11,13,15,17,19,21,23),6) if sum(d)==72]
assert roster6 and all(11 in d for d in roster6)
def cost(u,p):
    return u+p-F((u-p)**2,30)+(1-F(24*u+6*p,30))**2/(8-F(144,30))
assert all(cost(2,p)>3 for p in range(1,25))
assert int(2/(cost(2,0)-1))==2
assert (1052-26)//2-(10*9//2+1)-258==209
assert min((F(11,12)*f*f-3*f)/2 for f in range(24,27))>209
assert 10*23+4*(26-23)+10==252<258
print('whole pure-three without nine: six-host rosters contain an eleven-host and are impossible')
print('only four larger hosts remain for a whole pure-three component')
