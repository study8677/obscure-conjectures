from fractions import Fraction as F
import json
from pathlib import Path
import sys

record={}
for J in range(21,27):
    allowed=[r for r in range(4,min(24,J)+1) if r-F(r*r,J+1)<=3]
    r0=min(allowed)
    overlap=2*r0-J
    assert overlap>16
    heavy=max(1,22-overlap)
    modes=[]
    for k in range(12,28,2):
        A=40-J-k
        if A<1: continue
        mixed_min=576-(J-1)*(J-12)-(30-J)*(A-1)-2*k-heavy*(J-3)
        assert mixed_min>14*k
        modes.append([A,k,mixed_min,14*k])
    assert modes
    record[str(J)]={'heavy_min':r0,'heavy_max':heavy,'port_mixed_min_max':modes}

J=27; k=12; N=J*k
assert [(40-J-j,j) for j in range(12,28,2) if 40-J-j>=1]==[(1,12)]
assert all(r-F(r*r,J+1)>3 for r in range(4,25))
assert 16*(816-27*16)<15*(816-27*15) and 816-2*27*15==6
# The quadratic maximum occurs at its vertex, not the left endpoint.
budget=F(816**2,4*J)
assert 3*N*budget<2449**2
assert N*F(24,2*J*15)**2*3*budget<74**2
B=k*(J*(18-15)-3)
W=2449; V=1601; R=W+V
assert (1+B/F(N*16))*W < R
assert (R-W)**2+B*W**2/F(N*16)>B*N*12
need=J*(576-(J-1)*(J-12)-2*k)
assert R+74<need
record[str(J)]={'heavy_max':0,'mixed_upper':R+74,'mixed_lower':need}
for J in (22,24):
    assert J-4>16
    assert 26-J<40-J
    assert 1+J//2 >= 12
    record[str(J)]['attached_heavy_max']=26-J
print(json.dumps(record,sort_keys=True,indent=2))
if len(sys.argv)>1:
    assert record==json.loads(Path(sys.argv[1]).read_text())
