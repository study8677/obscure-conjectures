from ast import literal_eval
from fractions import Fraction as F
from sys import argv
q=F(3,4)
D=F(33,4)
center=lambda a:F(2*a-5,4)
assert center(0)==F(-5,4) and center(1)==F(-3,4) and center(2)==F(-1,4)
def opts(d):
 z=F(9,4)-F(d,2)
 return [e-z for e in (0,1)if abs(e-z)<=q]
assert opts(0)==[] and opts(1)==[F(-3,4)]
assert opts(2)==[F(-1,4)] and opts(3)==[F(-3,4),F(1,4)] and opts(4)==[F(-1,4),F(3,4)]
assert (4*center(1))**2>D*(4*q+12*F(-1,4))
assert 3*q+6*F(-1,4)==q and 3*F(1,4)==q
assert 3*center(1)!=center(2)
assert 2*q+2*F(-1,4)==1
assert q-F(1,4)==F(1,2) and F(-1,4)-F(1,4)==F(-1,2)
assert center(2)-center(1)==F(1,2)
assert 4*q+12*F(-1,4)==0 and center(2)!=0
for f in range(7):
 B=14-2*f
 assert 5*f+5+3*(B-1)==44-f
 assert 5*f+5+2*(B-1)==31+f<42
 for b in (0,1):
  B=14-2*f+b
  # Exact case upper bounds for s=2 or s=3.
  for s in (2,3):
   assert 5*f+2*B+2*(s-b)+(3 if s==2 else 0)<=41
 assert 5*f+2*(14-2*f)+2==30+f<42
 assert 5*f+2*(15-2*f)==30+f<42
assert 15>12 and 14-2*6==2 and 6*5+2*4==38
R=[literal_eval(l)for l in open(argv[1])]
assert len(R)==18 and len([r for r in R if max(r[:2])<=7])==15
print('closed nine-axis base excluded; marked host weight at most seven; 15 modes remain')
