from constraints import system
from fractions import Fraction as F
import sys
cases=[s.split()[1:] for s in open(sys.argv[1]) if s.startswith('COMP ')]
assert len(cases)==180
n,d,h,a,b,c=(297,15,16,3,11,18)
z=F(b*c,n)
DL=d*d+(1-b-c)*d+b*c-z
cap=int(max(DL+z,DL+2*d-b-c+z))
assert cap==4
for i in (152,153):
    _,H,*v=map(int,cases[i])
    roots=[tuple(v[k:k+8]) for k in range(0,len(v),8)]
    A,B,m=system(roots)
    ws=sorted(sum(row[:H]) for row in A)
    assert ws==[5]*6+[10]*6 and min(ws)>cap
    assert sum(ws)<sum(B[:H])
    print(i,'total available if all patterns distinct',sum(ws),'required',sum(B[:H]))
