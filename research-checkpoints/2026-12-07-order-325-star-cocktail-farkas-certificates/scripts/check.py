from fractions import Fraction as F
from pathlib import Path
from model import P,patterns,params
from collections import Counter
import json

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

cert=json.loads((Path(__file__).resolve().parents[1]/'certificate.json').read_text())
profile_keys={','.join(map(str,c)) for c in P}
assert len(P)==len(profile_keys)==280 and len(cert)==219 and set(cert)<=profile_keys

unresolved=[]
for c in P:
    key=','.join(map(str,c))
    if key not in cert:
        unresolved.append(c)
        continue
    types,rhs,lo,qmax=patterns(c)
    d=len(rhs)
    w=list(map(F,cert[key]))
    assert len(w)==d+len(lo)+1 and all(x>=0 for x in w[d:])
    for y in types:
        assert dot(w,(1,*y[1:d],*y[d:],-y[0]))<=0
    assert dot(w,(*rhs,*lo,-qmax))>0

assert len(unresolved)==61 and all(any(c[4:]) for c in unresolved)
assert [c for c in unresolved if not any(c[:4])]==[(0,0,0,0,0,0,7,0)]
assert sum(not any(c[4:]) for c in P)==12
assert 14*F(65,7)==130<154
print("Count",len(P),"rejected by exact witnesses",len(cert),"unresolved by these witnesses",len(unresolved))
print("pure stars all rejected",sum(not any(c[4:]) for c in P))
print("unresolved by numbers of stars and cocktails",sorted(Counter((sum(c[:4]),sum(c[4:]))for c in unresolved).items()))
for c in unresolved:
    print("remaining in relaxation",", ".join(f"{n} {params[i][0]}" for i,n in enumerate(c) if n))
