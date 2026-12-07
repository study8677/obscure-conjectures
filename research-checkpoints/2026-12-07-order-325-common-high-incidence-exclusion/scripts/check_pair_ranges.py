"""Check overlap compression against uncompressed exact dot/overlap pairs."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations,combinations_with_replacement
from pathlib import Path
import json
from model import model
from pairdata import local,range_all,pairdata

@lru_cache(None)
def local_group(i,x,y):
    result=set()
    for p in set(permutations(y)):
        ss={(F(0),0)}
        for xj,yj in zip(x,p,strict=True):
            ss={(r+s,k+l) for r,k in ss for s,l in local(i,xj,yj)}
        result.update(ss)
    return result

def replay(R,sh,t,u,ss,tt):
    q,a,_=t;p,b,_=u
    mu=a[-1]*b[-1]/R
    cap=(3-q-a[-1]**2/R)*(3-p-b[-1]**2/R)
    present=set();edges=set();zero=False
    for x in ss:
        for y in tt:
            pairs={(F(0),0)}
            for (i,_),a,b in zip(sh,x,y,strict=True):
                pairs={(r+s,k+l) for r,k in pairs for s,l in local_group(i,a,b)}
            for z,m in pairs:
                for bit in (0,1):
                    if (bit-z-mu)**2<=cap:
                        present.add(m)
                        if bit:edges.add(m)
                        else:zero=True
    return (max(edges,default=-1),zero),(min(present,default=0),max(present,default=0))

base=Path(__file__).resolve().parents[1]
M=json.loads((base/'manifest.json').read_text())
n=0
for key in M['profiles']:
    _,_,_,T,signs,sh,R=model(tuple(map(int,key.split(','))))
    for i,j in combinations_with_replacement(range(len(T)),2):
        args=R,sh,T[i],T[j],signs[i],signs[j]
        p=range_all(*args)
        assert p==replay(*args) and p[0]==pairdata(*args)
        n+=1
print('Exact uncompressed profile type pairs',n)
