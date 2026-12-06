from fractions import Fraction as F
from itertools import product
from next1960_projection import group_cap,one_base,aggregate

def long_host_cap(t):
 assert t in (3,5)
 d=7*t
 return [(0,F(0)),(2,F(d-1,d)),(4,F(2*d-4,d)),(6,F(3*d-9,d)),(12,F(d-1,d)),(14,F(2,1)),(16,F(3*d-1,d))]

layouts=[(2,3,2,(2,3)),(2,3,2,(5,)),(4,2,1,(2,3))]
def model1956(layout):
 s,j,e,W=layout
 K9=[(r,F(r*(10-r),10)) for r in range(10) if r*(10-r)<=30]
 E10=[(0,F(0)),(5,F(3,2)),(10,F(1))]
 if W==(5,):
  G=long_host_cap(5)+[(22,3-F(9,35))]
 else:
  assert W==(2,3)
  A=group_cap(12,2)
  B=long_host_cap(3)+[(22,3-F(9,21))]
  d={}
  for (i,u),(j0,v) in product(A,B):
   if u+v<=3:d[i+j0]=min(d.get(i+j0,F(3)),u+v)
  G=sorted(d.items())
 B=group_cap(8,2) if j==2 else sorted(one_base(8,3,[(0,1,4),(0,2,4),(1,2,4)]).items())
 vals=[aggregate(s,K9),aggregate(e,E10),G,B]
 P=[]
 for R in product(*vals):
  h=sum(r for r,_ in R)
  if h%2 and h<=23 and sum(e0 for _,e0 in R)<=3:P.append((h,*(r for r,_ in R)))
 return sorted(set(P)),(9*s,10*e,60,8*j)
if __name__=='__main__':
 for X in layouts:
  P,S=model1956(X)
  print(X,len(P),S)
