from fractions import Fraction as F
from pathlib import Path
import json,sys
from search import enumerate_cases
p=Path(sys.argv[1]);J=22;n=23
assert [r for r in range(4,J+1) if r-F(r*r,n)<=3]==[20,21,22]
assert [n*(3-r+F(r*r,n)) for r in (20,21,22)]==[9,27,47]
assert n*18-20**2==14>9
assert (n*19-20*21)**2>9*27 and n*19-20*21==17
assert (n*20-20*21-23)**2>9*27
assert n*20-20*22==20
# A full missing a minimal group; times refer to Gram units scaled by 23.
d=47-F(20**2,9)
assert 2*F(20**2,9)-47>1
assert d*(27-F(6**2,9))==F(23**2,9)
assert -F(20*6,9)-F(23,3)==-21 and -F(20*6,9)+F(23,3)<2
assert d*(47-1)<(F(22)-F(20,3))**2
# Nonneighbor limits and pair sharing.
assert 27*(4+F(23,3))<19**2
assert 47*(1+F(46,5))<22**2
assert 27*(1+F(46,4))<21**2
assert 47*(4+F(23,5))<21**2
assert F(2*21**2,47-22)>27
assert 2*F(2*21**2,47+1)-27>4
assert F(8,3)>2+F(10,23)
margin=F(4484,5)-21*(22-F(62,5))-2*22-F(103,5)*22
assert margin==198>max(10*19,5*19+6*17,4*19+18+6*17)
R=json.loads((p/'input.json').read_text())['pure_rows']
S=[r for r in R if r[1]<22]
assert len(R)==10 and len(S)==8
out={'heavy_excess_gap_when_no_extra_full':'8','graph_checks':enumerate_cases(),'pure_rows':S}
print(json.dumps(out,indent=2,sort_keys=True))
if len(sys.argv)>2:assert json.loads((p/'certificate.json').read_text())==out
