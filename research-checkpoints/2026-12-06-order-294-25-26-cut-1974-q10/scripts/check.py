import ast
from itertools import product
import sys
from pathlib import Path
lines=Path(sys.argv[1]).read_text().splitlines()
if len(sys.argv)>2:
    all_rows=Path(sys.argv[2]).read_text().splitlines()[1:]
    assert len(all_rows)==3525
    assert lines==[l for l in all_rows if dict(ast.literal_eval(l)[1]).get(20)==10]
assert len(lines)==5
for l in lines:
    _,H,L=ast.literal_eval(l);a,b=dict(H),dict(L)
    assert a[20]==10 and 9<=a.get(14,0)<=10 and a.get(18,0)<=1 and max(b)==13
sol=[]
for A1,A3,A5,B7,B9,B11 in product(range(12),range(1,12),range(1,12),range(6),range(4),range(2)):
    if A1+A3+A5+B7+B9+B11>12:
        continue
    for p,y,t in product(range(2),range(2),range(1,11)):
        if p+y>1:
            continue
        s=5*A5-t
        x=7*B7-p-s
        z=A1-x-y
        j=9*B9-y
        r=11*B11-z
        V=(x,y,z,p,j,r,s,t)
        U=(A1*B7,A1*B9,A1*B11,A3*B7,A3*B9,A3*B11,A5*B7,A3*A5)
        if not all(0<=v<=u for v,u in zip(V,U)):
            continue
        if p+j+r+t==3*A3 and x+t<=10 and r<=10:
            sol.append((A1,A3,A5,B7,B9,B11,V))
assert not sol
print('five degree tables and the empty small odd-base class verified')
