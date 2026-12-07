from fractions import Fraction as Q
from itertools import combinations_with_replacement,permutations
from functools import lru_cache
from pathlib import Path
import json,sys
prev=Path(__file__).resolve().parents[2]/'2026-12-07-order-325-common-high-incidence-exclusion'
sys.path.append(str(prev/'scripts'))
from model import model
from pairdata import local
from bitrange import bit_range

@lru_cache(None)
def grp(i,x,y):
    allv=set()
    for zs in set(permutations(y)):
        v={(Q(0),0)}
        for a,b in zip(x,zs,strict=True):
            v={(p+q,ii+jj) for p,ii in v for q,jj in local(i,a,b)}
        allv.update(v)
    return allv

def explicit(R,sh,t,u,ss,tt):
    q,a,_=t;p,b,_=u
    x,y=a[-1],b[-1]
    mu=x*y/R
    cap=(3-q-x*x/R)*(3-p-y*y/R)
    result=[set(),set()]
    for g in ss:
        for h in tt:
            acc={(Q(0),0)}
            for (i,_),a,b in zip(sh,g,h,strict=True):
                acc={(p+q,ii+jj)for p,ii in acc for q,jj in grp(i,a,b)}
            for p,k in acc:
                for bit in range(2):
                    if (bit-p-mu)**2<=cap:result[bit].add(k)
    return tuple((min(x),max(x))if x else None for x in result)

n=0
base=Path(__file__).resolve().parents[1]
for key in json.loads((base/'manifest.json').read_text()):
    A,r,d,T,S,sh,R=model(tuple(map(int,key.split(','))))
    for i,j in combinations_with_replacement(range(len(T)),2):
        arg=R,sh,T[i],T[j],S[i],S[j]
        assert bit_range(*arg)==explicit(*arg)
        n+=1
print('bit-conditioned exact type-pair checks',n)
