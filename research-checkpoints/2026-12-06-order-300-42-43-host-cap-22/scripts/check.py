from fractions import Fraction as F
from pathlib import Path
import json,sys
from search import enumerate_cases
p=Path(sys.argv[1]);J=23;n=24
assert [r for r in range(4,J+1) if r-F(r*r,n)<=3]==[21,22,23]
assert [n*(3-r+F(r*r,n)) for r in (21,22,23)]==[9,28,49]
assert n*19-21**2==15 and 15>9
assert (n*20-21*22)**2>9*28 and n*20-21*22==18
assert n*21-21*22>24 and (n*21-21*22-24)**2>9*28
assert n*21-21*23==21 and 21**2==9*49
assert F(22)-F(7,3)*6 not in (0,24)
assert F(23)-F(7,3)*3 not in (0,24)
assert 28*(4+F(24,3))<20**2
assert 49*(1+F(48,5))<23**2
assert 28*(1+F(48,3))<22**2
assert 49*(4+F(24,5))<22**2
assert F(2*22**2,49-23)>28
assert 2*F(2*22**2,49+1)-28>4
assert F(8,3)>2+F(9,24)
gap=F(4484,5)-22*(23-F(62,5))-2*20-10*20-(F(168,5)-23)-F(103,5)*20
assert gap==1
R=json.loads((p/'input.json').read_text())['pure_rows']
S=[r for r in R if r[1]<23]
assert len(R)==11 and len(S)==10
out={'mixed_pairing_gap':str(gap),'graph_checks':enumerate_cases(),'pure_rows':S}
print(json.dumps(out,indent=2,sort_keys=True))
if len(sys.argv)>2:assert json.loads((p/'certificate.json').read_text())==out
