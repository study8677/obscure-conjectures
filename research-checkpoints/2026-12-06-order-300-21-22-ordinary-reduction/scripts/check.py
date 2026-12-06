from ast import literal_eval
from pathlib import Path
import sys
from arithmetic import modes,settings
T=list(map(literal_eval,Path(sys.argv[1]).read_text().splitlines()))
assert T==[(300,21,22,(5,15,24),(4,84,211),44,'integer'),(300,21,22,(5,15,24),(7,65,227),158,'integer')]
for r in T:
    w,z,p,q,eh,nh,el,nl,m1,m0,T0,delta,kmax=settings(r)
    # This is a per-vertex bound, not just the average-cut mark restriction.
    assert kmax==int(5*p/delta)==8 and 22-kmax>nh==8
    R,counts=modes(r)
    assert R==[(3,15,2,6),(1,15,0,8)]
    assert counts=={"deficit":29}
    pairs={tuple(sorted((a,b))) for a,b,c,k in R}
    for a,b,c,k in R:
        common_allowed=[d for d in range(1,eh+3)
             if tuple(sorted((d,a))) in pairs and tuple(sorted((d,b))) in pairs]
        if c:assert not common_allowed
    assert 22-8==14
    assert r[5]%15!=0
    print(f'H={r[5]}: an ordinary-only high graph would consist of K15 components; impossible.')
