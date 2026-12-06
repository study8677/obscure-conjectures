from fractions import Fraction as F
from pathlib import Path
import json,sys
from search import enumerate_cases
p=Path(sys.argv[1]);J=21;n=22
assert [r for r in range(4,J+1) if r-F(r*r,n)<=3]==[19,20,21]
assert [n*(3-r+F(r*r,n))for r in (19,20,21)]==[9,26,45]
assert n*17-19**2==13>9
assert (n*18-19*20)**2>9*26 and n*18-19*20==16
assert n*19-19*21==19
d=45-F(19**2,9)
assert d==F(44,9) and 2*F(19**2,9)-45>1
assert (F(38,3)+2)**2>22*d
assert 4+F((-20+F(38,3))**2,d)==15
assert (F(19,3)-21)**2==44*d
assert 26*(4+F(22,3))<18**2
assert 45*(1+F(44,6))<21**2
assert 26*(1+F(44,4))<20**2
assert 45*(4+F(22,5))<20**2
assert F(2*20**2,45-21)>26
assert 2*F(2*20**2,45+1)-26>4
assert F(20,7)>2+F(13,22)
margin=F(4484,5)-20*(21-F(62,5))-2*22-(F(168,5)-21)-F(103,5)*22
assert margin==215>max(11*18,11*18+16)
R=json.loads((p/'input.json').read_text())['pure_rows']
S=[r for r in R if r[1]<21]
assert len(R)==8 and len(S)==7
out={'mixed_pairing_gap':str(margin-214),'graph_checks':enumerate_cases(),'pure_rows':S}
assert sum(q['low_graphs']for q in out['graph_checks'])==24
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>2:assert json.loads((p/'certificate.json').read_text())==out
