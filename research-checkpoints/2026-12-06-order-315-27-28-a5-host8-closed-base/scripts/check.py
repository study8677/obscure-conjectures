from fractions import Fraction as F
from ast import literal_eval
from sys import argv
d=F(97,84)
def allowed(H,r):
 return [x for x in range(-2,13)if F(r)-F(r*r,H)+(r-H*(F(x,16)+F(2,21)))**2/(H*(1+H*F(13,84)))<=d]
assert max(allowed(8,1))==4 and not allowed(8,2)
assert 7*12+18*9+3*4<276
def needed(A,k,c):return 276+7-12*(A-1)-11*k-c
assert [needed(A,22-A,A-1)for A in (4,6,8)]==[46,42,38]
assert 6*5<38
for f in range(7):
 B=14-2*f
 # At twelve axes or the (3,4)-sign class on eleven axes.
 assert max(5*f+2*B+min(B,12),5*f+2*B+2+min(B-1,9))<=41
 C=B+1
 v=5*f+2*C+min(C,9)
 if v>=42:assert f==3 and C==9 and v==42
 assert 5*f+2*C+min(C,12)<=43
 w=5*f+2*B+2+min(B-1,4)
 if w>=38:assert w==38
 assert 5*f+2*C+min(C,4)<=39 and 5*f+2*C<38
 # Eleven axes, the (1,6) and (2,5) groups.
 assert 18+3*f+1<38 and 35+f<42
 if B<=5:
  assert 5*f+3*B+2<=39
 if C<=4:assert f==6 and 5*f+3*C+1==40
 # Ten axes: bounds at B_-=0 and B_-=1, respectively.
 assert 5*f+2*B+min(10,B)<=40
 assert 5*f+2*B+3+min(6,B-1)<=40
 assert 5*f+2*B+4+min(3,B-2)<=40
 assert 5*f+2*B+2+min(7,B-1)<=40
 assert 5*f+2*C+min(10,C)<=42
 assert 5*f+2*C+2+min(4,C-1)<=41
 assert 5*f+2*C+2+min(3,C-1)<=40
 assert 5*f+2*C+min(7,C)<42
 assert 5*f+2*B+min(4,B)<=41 and 5*f+2*C+min(4,C)<=41
 assert 5*f+2*B+3+min(4,B-1)<=41
 assert 5*f+2*B+4+min(4,B-2)<=41
 assert 5*f+2*C+2+min(4,C-1)<=41
 assert 5*f+2*C+2<39 and 5*f+2*B+4<39
R=[literal_eval(s)for s in open(argv[1])]
assert len(R)==25
assert len([x for x in R if x[1]!=8 or x[4]==x[0]-1])==18
print('weight-eight host components with ten, eleven or twelve axes excluded; 18 modes remain')
