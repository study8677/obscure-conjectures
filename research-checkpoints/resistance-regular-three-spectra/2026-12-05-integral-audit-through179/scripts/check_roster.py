from pathlib import Path
from ast import literal_eval
import re,sys
import certify_frames as cf
from simple_screen import test
keys={}
for key in '175A 175B 175C 175D 176A 176B 176C 176D'.split():
    rank,n,d,e,j,a,b,l,h,S,F,mh=cf.CASES[key]
    keys[n,d,e,(j,a,b),rank,h]=key
seen=set()
for line in Path('CANDIDATES.txt').read_text().splitlines():
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)',line)
    assert m
    n,d,e=map(int,m.groups()[:3]);r,ms=map(literal_eval,m.groups()[3:5]);h=int(m[6])
    k=(n,d,e,r,ms[0],h)
    assert n in (175,176) and k not in seen;seen.add(k)
    if k in keys:result=keys.pop(k)
    else:
        result=test(n,d,e,r,ms,h)
        assert result is not None
    print(n,d,e,*r,*ms,h,result)
assert not keys and len(seen)==16
