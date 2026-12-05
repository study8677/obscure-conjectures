from pathlib import Path
from ast import literal_eval
import re,sys
import certify_frames as cf
from simple_screen import test
keys={}
for key in '162A 162B 162C 162D 162E 162F 162G'.split():
    rank,n,d,e,j,a,b,l,h,S,F,mh=cf.CASES[key]
    keys[n,d,e,(j,a,b),rank,h]=key
keys[162,23,24,(3,18,27),1,120]='SIGNED_162'
seen=set()
for line in Path('CANDIDATES.txt').read_text().splitlines():
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)',line)
    assert m
    n,d,e=map(int,m.groups()[:3]);r,ms=map(literal_eval,m.groups()[3:5]);h=int(m[6])
    k=(n,d,e,r,ms[0],h)
    assert n in (162,164) and k not in seen;seen.add(k)
    if k in keys:result=keys.pop(k)
    else:
        result=test(n,d,e,r,ms,h)
        assert result is not None
    print(n,d,e,*r,*ms,h,result)
assert not keys and len(seen)==22
