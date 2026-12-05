from pathlib import Path
from ast import literal_eval
import re,sys
import certify_frames as cf
from simple_screen import test
keys={}
for key in Path('CASES_160.list').read_text().split():
    rank,n,d,e,j,a,b,l,h,S,F,mh=cf.CASES[key]
    keys[n,d,e,(j,a,b),rank,h]=key
seen=set();axial=0
for line in Path('CANDIDATES.txt').read_text().splitlines():
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)',line)
    assert m
    n,d,e=map(int,m.groups()[:3]);r,ms=map(literal_eval,m.groups()[3:5]);h=int(m[6])
    k=(n,d,e,r,ms[0],h)
    assert n==160 and k not in seen;seen.add(k)
    if k in keys:result=keys.pop(k)
    elif (d,e,r)==(17,18,(4,12,20)):
        assert 0<h<160
        axial+=1;result='AXIAL'
    else:
        result=test(n,d,e,r,ms,h)
        assert result is not None
    print(n,d,e,*r,*ms,h,result)
assert not keys and axial==5 and len(seen)==25
