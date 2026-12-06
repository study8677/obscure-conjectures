from fractions import Fraction as F
from pathlib import Path
import json,sys
p=Path(sys.argv[1])
J=24
norm=lambda r:r-F(r*r,J+1)
res=lambda r:3-norm(r)
assert [r for r in range(4,J+1)if norm(r)<=3]==[22,23,24]
assert 20-F(22**2,25)==1-res(22)>res(22)
for r in (23,24):
    q=r+22-J-F(22*r,25)
    assert q>0 and q*q>res(22)*res(r)
assert [25*res(r) for r in (22,23,24)]==[9,29,51]
assert 25*(22-F(23**2,25))==21 and 25*(23-F(23*24,25))==23
assert 25*(24-F(24**2,25))==24
# A middle has at most two nonadjacent middle or full lows.
assert 29*(4+F(25,3))<21**2
assert 29*(1+F(50,3))<23**2
# A full has at most three nonadjacent middle lows.
assert 51*(4+F(25,4))<23**2
# Full groups' residual mean comparisons (scaled).
assert 4*51-12*24<0
assert (2*24)**2>26*(2*51-2*24)
assert (1+F(50,3))*(1+F(50,2))<24**2
# A middle cannot miss both nonadjacent fulls, and two middles
# cannot both miss the same pair of adjacent fulls.
assert F(2*23**2,51-24)>29
assert 2*F(2*23**2,51+1)-29>4
A=1;k=45-J-A
gap=F(4484,5)-(J-1)*(J-F(62,5))-2*k-8*(J-3)-F(103,5)*k
assert gap==10 and J-11>0
R=json.loads((p/'input.json').read_text())['pure_rows']
U=[r for r in R if r[1]<24]
assert len(R)==13 and len(U)==11
out={'mixed_pairing_gap':str(gap),'pure_rows':U}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>2:assert json.loads((p/'certificate.json').read_text())==out
