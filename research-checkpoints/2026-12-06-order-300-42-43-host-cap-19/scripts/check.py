from fractions import Fraction as F
from pathlib import Path
import json,sys
from search import enumerate_cases
p=Path(sys.argv[1]);J=20;n=21
assert [r for r in range(4,J+1) if r-F(r*r,n)<=3]==[18,19,20]
assert [n*(3-r+F(r*r,n)) for r in (18,19,20)]==[9,25,43]
assert n*16-18**2==12>9
assert (n*17-18*19)**2==9*25
assert n*18-18*20==18
assert F(17)-10 not in (0,21) and F(38)-10 not in (0,21)
assert F(19)-5 not in (0,21) and F(19)+30 not in (0,21)
assert 2*(18**2//9)-43>1
assert 147<14**2
assert F(6**2,9)+F((-19+12)**2,7)==11
assert 4*14+12*(-7)<0
assert 2*(1+F((-20+6)**2,7))-43>1
assert 2*16-2*14==4
# Nonneighbor limits for the moderate and full lows.
assert 25*(4+F(21,3))<17**2
assert 43*(1+F(42,6))<20**2
assert 25*(1+F(42,4))<19**2
assert 43*(4+F(21,5))<19**2
assert F(2*19**2,43-20)>25
assert 2*F(2*19**2,43+1)-25>4
assert F(20,7)>2+F(14,21)
margin=F(4484,5)-19*(20-F(62,5))-2*24-F(103,5)*24
assert margin==210>max(12*17,13*17-12)
R=json.loads((p/'input.json').read_text())['pure_rows']
S=[r for r in R if r[1]<20]
assert len(R)==7 and len(S)==5
out={'mixed_pairing_gap':str(margin-(13*17-12)),'graph_checks':enumerate_cases(),'pure_rows':S}
print(json.dumps(out,indent=2,sort_keys=True))
if len(sys.argv)>2:assert json.loads((p/'certificate.json').read_text())==out
