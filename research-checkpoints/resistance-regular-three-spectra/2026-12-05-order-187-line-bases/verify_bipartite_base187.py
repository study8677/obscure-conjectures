from math import comb

def table(A,extra):
 B=17-A;out=[]
 for x in range(2,A+1):
  for y in range(2,B+1):
   a,b=A-x,B-y;l=a+b
   if l not in (1,3,5):continue
   h=comb(x-1,2)+comb(y-1,2)+a*(x-1)+b*(y-1)
   if h<=(123-l)//2<=h+extra*l+comb(l,2):out.append((x,y,l))
 return out
assert table(6,2)==[(2,10,5),(3,9,5),(3,11,3),(4,8,5),(4,10,3),(5,7,5),(5,9,3),(6,6,5),(6,8,3)]
for a in (7,8):
 assert all(l==5 and (x*y>=27 or (a,x,y)==(7,2,10)) for x,y,l in table(a,2))
assert table(6,0)==[(2,10,5),(3,9,5),(4,8,5),(5,7,5)]
assert all(11*x!=6*y for x,y,_ in table(6,0))
from fractions import Fraction as Q
assert [(s,k) for s in range(4) for k in range(15) if Q(s,6)+Q(k,16)==1]==[(3,8)]
print('PASS: exact endpoint degree, triangle and row-sum tables.')
