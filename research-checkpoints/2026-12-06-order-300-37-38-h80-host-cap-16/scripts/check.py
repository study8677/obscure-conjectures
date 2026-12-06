from fractions import Fraction as F
from pathlib import Path
import json,sys
p=Path(sys.argv[1]);J=17;n=18
assert [r for r in range(4,J+1) if r-F(r*r,n)<=3]==[15,16,17]
assert [n*(3-r+F(r*r,n))for r in (15,16,17)]==[9,22,37]
assert n*13-15**2==9 and n*14-15**2==27
assert 9*22<30**2 and {6,-12}.isdisjoint({-6,12})
assert {3,-15}.isdisjoint({-3,15})
assert 2*F(12**2,9)-22+14>18
assert (F(12*15,9)+16-18)**2>(22-F(12**2,9))*(37-F(15**2,9))
assert 2*F(15**2,9)-37+17>18
assert 22*(4+F(18,4))<14**2
assert 37*(4+F(18,7))<16**2
assert 22*(1+F(36,4))<16**2
# Opposite signs: >=14 heavy masks require >=3 degree-two vertices on each side.
assert 2*14-17-8==3
assert 576-16*5-16*22==144>max(10*14,11*12)
R=json.loads((p/'modes.json').read_text())['ordinary_modes']
S=[r for r in R if r[1]!=17]
assert len(R)==8 and len(S)==6
T=json.loads((p/'abstract-counts.json').read_text())
V={k:v for k,v in T.items()if '17' not in k.split(',')}
assert len(T)==18 and sum(T.values())==212 and len(V)==11 and sum(V.values())==126
record={'ordinary_modes':S,'abstract_counts':V}
print(json.dumps(record,indent=2,sort_keys=True))
if len(sys.argv)>2: assert json.loads((p/'certificate.json').read_text())==record
