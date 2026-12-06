from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json,sys
p=Path(__file__).resolve().parent.parent/'certificates'
modes={}
for t in range(4,14):
    l=13-t;n=42-2*t
    a=[s for s in range(n-2) if s-F(s*s,n)<=3]
    assert a==([0,1,2,3,n-3] if t<13 else [0,1,2,3,4,12,13])
    vals=[]
    for h in (1,2):
        vset=[]
        for u,v in product(range((3-h)*l+1),range(h*l+1)):
            s=h+u+v
            if s-F((h-u+v)**2,n)<=3:
                assert s<=3
                vset.append([u,v])
        vals.append(vset)
    modes[str(t)]={'dimension_denominator':n,'equal_selected_ports':a,'one_and_two_upper_optional_counts':vals}
assert 29*(1+F(28,6))<13**2
for f in range(10,14):
    assert 2/max(F(1,a)+F(1,b) for a,b in product(range(1,6),repeat=2) if a+b>=f-3)>2+F(f,14)
assert 14-3>10 and 20-13+2==9
assert 3*18-6*10<0
for n in range(24,35,2):
    cats=[(1,2*n+1),(0,n),(-1,1),(2,n+4),(1,1),(3,9)]
    thin=(2,4,5) if n>=26 else (2,4)
    for i in thin:
        for j in range(6):
            b,d=cats[i];c,e=cats[j]
            assert n-b*c>0 and (n-b*c)**2>d*e
    assert F(n+4,n-12)<3 and F(2*(n+4),n-5)<3 and F(2*n+1,n-12)<5
for n in (22,24):
    assert (2*n-6-n)**2>9*(n+4) and (2*n-3-n)**2>9
assert 576-12-2*24-30-14*24==150
assert 576-12-3*24-30-14*24==126
for r in (1,2):
    assert 9*8+(8-4*r)*7+6*r+20<150
assert max(9*8+6*7+8+20,13*8+20,9*8+6*7+6+20,9*8+4*7+6+20,9*8+2*7+20)<150
assert 9*7+2*9<126
R=json.loads((p/'roster-input.json').read_text())
survive=[r for r in R if not any(c[0]=='O' and len(c[1])==3 for c in r)]
assert len(R)==23 and len(survive)==13
out={'gauge_checks_by_triple_port_count':modes,'excluded_abstract_rows':10,'surviving_abstract_rows':survive}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert out==json.loads((p/'certificate.json').read_text())
