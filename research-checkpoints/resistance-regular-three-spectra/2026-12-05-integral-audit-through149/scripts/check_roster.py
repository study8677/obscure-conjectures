"""Relate every corrected arithmetic row to one proof or a rank-one obstruction."""
from fractions import Fraction as Q
from ast import literal_eval
from math import isqrt
from pathlib import Path
import re,sys
import certify_frames as cf
labels='147Q 147R 147S 147T 147U 147V 147W 147X 148A 148B 148C'.split()
keys={}
for key in labels:
    rank,n,d,e,j,a,b,l,h,S,F,mh=cf.CASES[key]
    keys[n,d,e,(j,a,b),rank,h]=key
keys[147,17,18,(1,14,21),2,79]='147-orthogonal'
assert len(keys)==12
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)',line)
    assert m
    n,d,e=map(int,m.groups()[:3]);roots,ms=map(literal_eval,m.groups()[3:5]);h=int(m[6])
    k=(n,d,e,roots,ms[0],h)
    assert n in (147,148)
    if k in keys:
        result=keys.pop(k)
    else:
        assert 1 in ms and n==147
        j=roots[ms.index(1)]
        a,b=(r for r in roots if r!=j)
        p,q=[Q(v*(v+1-a-b)+a*b)-Q(a*b,n) for v in (d,e)]
        w=p/q
        assert w>0 and (isqrt(w.numerator)**2!=w.numerator or isqrt(w.denominator)**2!=w.denominator)
        result='NONSQUARE:'+str(w)
    print(n,d,e,*roots,*ms,h,result)
assert not keys
