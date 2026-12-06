from fractions import Fraction as F
from itertools import combinations_with_replacement
def system():
 hist=[(11,128),(13,44)]
 rows=[]
 for h,n0 in hist:
  for j in [0,1,2,3,11,12,13]:
   for r,z,deg in [(2*s,F(s)-F(s*s,10),s)for s in range(7)]+[(8,F(9,10),7)]:
    for n in range(min(6,h-r-j)+1):
     for S in combinations_with_replacement(range(1,12),n):
      e=h-j-r-sum(S)
      if not 0<=e<=27:continue
      cost=F(j)-F(j*j,14)+z+sum(F(s)-F(s*s,12)for s in S)+F(e,e+1)
      if cost>3:continue
      p11=sum(s*(s-1)for s in S)
      t11=sum(s*(s-1+min(12,s-1+min(15,25-h)-4))for s in S)
      p13=j*(j-1)
      t13=j*(j-1+min(12,j-1+min(13,25-h)-4))
      p82=r*deg
      t82=r*(deg+min(12,deg+min(17,25-h)-4))
      rows.append((int(h==11),int(h==13),sum(S),j,r,e,p11,p13,p82,-t11,-t13,-t82))
 rhs=[128,44,6*176,13*14,16*18,10*16+14*18+3*14,6*1100,1248,1760,-6*3102,-3250,-5120]
 return list(zip(*rows)),rhs,6,len(rows)
if __name__=='__main__':
 A,b,E,N=system()
 y=[(0,100),(1,-100),(2,-100),(3,-100),(4,-100),(5,92),(6,100),(7,98),(8,23),(9,36),(10,40),(11,2)]
 assert all(j<E or v>=0 for j,v in y)
 r=sum(b[j]*v for j,v in y)
 assert r<0 and all(sum(A[j][i]*v for j,v in y)>=0 for i in range(N))
 print('g16 special pattern test: columns',N,'exact RHS',r)
