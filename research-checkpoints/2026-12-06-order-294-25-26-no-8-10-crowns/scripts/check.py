from fractions import Fraction as F
from math import comb
def floor_mom(S,n):
 if not n:
  assert S==0
  return 0
 q,r=divmod(S,n)
 return n*comb(q,2)+r*q
for J in (8,10):
 p=J//2
 k=28-J
 for a in range(19-J):
  m=2*(k-a)
  t=p*(F(m,4)-5)
  W=2*p*m+92*t
  assert 0<=t<=20 and 437-F(92,5)*t>0
  D0=(J*(14*k-42+(p-1)*(18-J-a))-m*p*(p-5)-W/2-a*J*(J-6))*F(2,p)
  s=2*p+92*t/(20+4*t)
  tested=0
  gap=None
  for e in range(comb(a,2)+1):
   for q in range(a*(24-J)-2*e+1):
    if floor_mom(q,m)+floor_mom(2*e,a)>(13-J)*comb(a,2)+e:
     continue
    D=D0-4*(q+2*e)
    if D<0 or (J==8 and a==10 and D/2+q>12*m):
     continue
    r=D/m
    lower=r*r+4*p+F(92,5)*t+(r+s)**2/(m-p-1)
    assert lower>D,(J,a,e,q,D)
    tested+=1
    gap=lower-D if gap is None else min(lower-D,gap)
  assert tested>0 and gap>0
  print(f'weight {J}, all-select {a}: {tested} candidates, exact minimum gap {gap}')
