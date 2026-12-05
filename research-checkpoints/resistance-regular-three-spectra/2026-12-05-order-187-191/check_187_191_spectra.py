from simple_screen import test
from certify_frames import CASES
from fractions import Fraction as Q
from ast import literal_eval
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
expected={(187,14,15,(2,11,17),(8,43,135),166),
          (189,56,60,(3,51,63),(1,41,146),177)}
codes=set(Path(sys.argv[2]).read_text().split())
rejected=0
for line in s.splitlines():
 p=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)',line)
 if p:
  n,d,e=map(int,p.groups()[:3]);r,m=map(literal_eval,p.groups()[3:5]);h=int(p.group(6));item=(n,d,e,r,m,h)
  if item in expected:expected.remove(item);continue
  if test(*item) is not None:
   assert m[0]==1
   rejected+=1;continue
  c=f'{n}_{d}_{e}_{m[0]}'
  codes.remove(c)
  k,nn,dd,ee,x,y,z,l,h2,S,F,mh=CASES[c]
  assert (k,nn,dd,ee,(x,y,z),l,h2)==(m[0],n,d,e,r,n-h,h)
  assert F==Q(y*z,n).denominator and S==F*(y-x)*(z-x)
 elif line.startswith('survivor '):
  raise ValueError(line)
assert not expected and not codes and rejected==4,(expected,codes,rejected)
print('PASS: all spectra in orders 187–191 accounted for.')
