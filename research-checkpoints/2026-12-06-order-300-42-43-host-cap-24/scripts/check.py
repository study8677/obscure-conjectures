from pathlib import Path
from fractions import Fraction as F
import json,sys
p=Path(sys.argv[1]);rec={}
for J in range(25,30):
    norm=lambda r: r-F(r*r,J+1)
    res=lambda r: 3-norm(r)
    assert [r for r in range(4,J+1) if norm(r)<=3]==list(range(J-2,J+1))
    if J in (25,26,27):
        r=J-2
        q=2*r-J-F(r*r,J+1)
        assert q>res(r) and 1-q==res(r)
        for s in range(r+1,J+1):
            o=r+s-J;v=o-F(r*s,J+1)
            assert o>24 or (v>0 and v*v>res(r)*res(s))
    if J==28:
        assert 2*26-28==24
        assert 24-F(26**2,29)>res(26)
    if J==26:
        assert 3*31-6*23<0
        assert 31*(4+F(27,3))<23**2
    if J==25:
        assert 3*30-6*22<0
        assert 30*(4+F(26,3))<22**2
        assert 30*(1+F(52,3))<24**2
        assert 2*F(24**2,27)-30>4
    h={25:8,26:6,27:6,28:4,29:4}[J]
    A=1+(J%2);k=45-J-A
    lo=F(4484,5)-(J-1)*(J-F(62,5))-2*k-h*(J-3)-(F(168,5)-J)*(A-1)
    delta=lo-F(103,5)*k
    assert delta>0 and J-11>0
    rec[str(J)]={'max_heavy_at_some_high':h,'minimum_gap':str(delta)}
R=json.loads((p/'input.json').read_text())['pure_rows']
S=[r for r in R if r[1]<=24]
assert len(R)==22 and len(S)==13
out={'bounds':rec,'pure_rows':S}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>2:assert json.loads((p/'certificate.json').read_text())==out
