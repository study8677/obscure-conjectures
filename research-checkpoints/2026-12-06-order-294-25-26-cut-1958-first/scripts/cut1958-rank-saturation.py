from fractions import Fraction as F
from math import lcm
from runpy import run_path
from pathlib import Path
B=run_path(str(Path(__file__).with_name('cut1960-generic-packing.py')))
assert B['cases'](1958)=={12:{60:77},14:{61:85}}
assert all(r>85 for r in B['bounds'](1958,19).values())
C=1958;q=14;g=61;h16=119+q-2*g;h18=3+g-2*q
assert (h16,h18)==(11,36)
packs=[]
for s in range(5):
 for j in (0,2,3,4):
  for e in range(4):
   if 9*s+8*j+10*e != h18:continue
   for a in ((2,2),(4,)):
    b=() if j==0 else (j,) if j<4 else None
    choices=(b,)if b is not None else ((2,2),(4,))
    for b in choices:
     r=13+28-len(a)+11+14+9*s+5*j-len(b)+6*e
     if r<=85:packs.append((s,j,e,a,b,r))
assert packs==[(0,2,2,(2,2),(2,),85)]
ds=(14,14,14,12,8,8,10,2,2)
P=lcm(*ds)
assert P==840 and P//12%3!=0 and all(P//d%3==0 for d in ds if d!=12)
rs=[r for r in range(12)if (P//12*r*(12-r))%3==0]
assert rs==[0,3,6,9]
assert F(3*(12-3),12)==F(9*(12-9),12)==F(9,4)
assert min(F(13,14),F(7,8),F(9,10),F(1))>F(3,4)
assert F(6*(12-6),12)==3 and 6%2==0
print('1958 rank-85 q14/g61 layout:',packs[0],'; K11 mask sizes ruled out:',rs[1:])
