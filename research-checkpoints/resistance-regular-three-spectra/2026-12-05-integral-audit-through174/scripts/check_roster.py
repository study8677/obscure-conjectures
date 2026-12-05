from pathlib import Path
from ast import literal_eval
import re
import certify_frames as cf
from simple_screen import test
keys={}
for key in '165A 165B 165C 165D 168A 168B 168C 171A 174A'.split():
    rank,n,d,e,j,a,b,l,h,S,F,mh=cf.CASES[key]
    keys[n,d,e,(j,a,b),rank,h]=key
seen=set()
for line in Path('CANDIDATES.txt').read_text().splitlines():
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)',line)
    assert m
    n,d,e=map(int,m.groups()[:3]);r,ms=map(literal_eval,m.groups()[3:5]);h=int(m[6])
    k=(n,d,e,r,ms[0],h)
    assert n in (165,168,170,171,174) and k not in seen;seen.add(k)
    if k in keys:result=keys.pop(k)
    else:
        result=test(n,d,e,r,ms,h)
        assert result is not None
    print(n,d,e,*r,*ms,h,result)
assert not keys and len(seen)==21
