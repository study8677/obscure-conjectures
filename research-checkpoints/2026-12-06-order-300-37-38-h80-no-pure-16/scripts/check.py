from fractions import Fraction as F
from pathlib import Path
import json,sys
p=Path(sys.argv[1]);J=16;n=17
assert [r for r in range(4,J+1)if r-F(r*r,n)<=3]==[14,15,16]
assert [n*(3-r+F(r*r,n))for r in (14,15,16)]==[9,21,35]
assert 3*9-6*8<0
assert F(25,2)+F(289,34)==21
assert 18+(35-18)==35 and -16-18<-(35-18)
assert 10*F(14*11,16)+2*F(15*12,16)+2*13<151
assert 10*11+2*12+13<151 and 11*11+13<151 and 11*11+2*12<151
for r,possible,allowed in ((1,(14,-3),{-6}),(2,(11,-6),{5}),(3,(8,-9),{-1})):
    sq=2*(n*(3-r)+r*r)
    assert {a+b for a in possible for b in possible if (a+b)**2<=sq}==allowed
assert 2*F(11**2,9)-21+13>17
assert (F(11*14,9)+15-17)**2>(21-F(11**2,9))*(35-F(14**2,9))
assert 2*F(14**2,9)-35+16>17
assert 21*(4+F(17,5))<13**2
assert F(24,7)>1+F(10*4,17)
assert 4*35-12*16<0 and (2*16)**2>18*(2*35-2*16)
assert (1+F(34,3))*(1+F(34,2))<16**2
assert 21*(1+F(34,4))<15**2
proj=F(13**2,2*19)+F(17**2,2*51)
cross=F(13**2,2*19)-F(17**2,2*51)
assert (4+F(17,4))-proj<1 and cross>1
assert -13+F(17,4)<0 and 4+F(17,6)<proj
assert 576-15*4-2*22-(29-16)-14*22==151
assert max(11*13,8*12+3*13+11)<151
R=json.loads((p/'input.json').read_text())['ordinary_modes']
S=[r for r in R if r[1]!=16]
assert len(R)==6 and len(S)==5
T=json.loads((p/'abstract-input.json').read_text())
U={k:[row for row in rows if not any(c[0]=='O' and 16 in c[1]for c in row)]for k,rows in T.items()}
U={k:len(v)for k,v in U.items()if v}
assert len(T)==11 and sum(map(len,T.values()))==126 and len(U)==10 and sum(U.values())==100
out={'ordinary_modes':S,'abstract_counts':U}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>2:assert json.loads((p/'certificate.json').read_text())==out
