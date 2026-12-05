"""Assign every exact necessary spectrum to its verified exclusion."""
from pathlib import Path
from ast import literal_eval
import re,sys
import certify_frames as cf
from simple_screen import test
keys={}
for key in '150A 150B 150C 150D 150E 150F 150G 152A 152B 153A 154A 154B 156A'.split():
    rank,n,d,e,j,a,b,l,h,S,F,mh=cf.CASES[key]
    keys[n,d,e,(j,a,b),rank,h]=key
keys[150,12,13,(1,10,15),6,6]='ROOT_ONE_150'
keys[150,12,13,(1,10,15),7,132]='ROOT_ONE_150'
keys[152,41,46,(2,38,48),1,44]='SIGNED_152'
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)',line)
    assert m
    n,d,e=map(int,m.groups()[:3]);r,ms=map(literal_eval,m.groups()[3:5]);h=int(m[6])
    k=(n,d,e,r,ms[0],h)
    assert k not in seen;seen.add(k)
    if k in keys:result=keys.pop(k)
    else:
        result=test(n,d,e,r,ms,h)
        assert result is not None
    print(n,d,e,*r,*ms,h,result)
assert not keys and len(seen)==30
