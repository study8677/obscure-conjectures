from ast import literal_eval
from fractions import Fraction as Q
import re
for row in open('SCREEN_189_194.out'):
 m=re.fullmatch(r'survivor (192) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)\n',row)
 if not m:continue
 n,d,e=map(int,m.groups()[:3]);roots,mult=map(literal_eval,m.groups()[3:5]);h=int(m[6]);l=n-h
 if (e-d)%2==0:continue
 x,y,z=roots;s1=x+y+z;s2=x*y+x*z+y*z;s3=x*y*z
 def parity(t):
  m3=s1*t*(t+1)-s2*t+s3-Q(s3,n)
  assert m3.denominator==1
  B=m3-t*(t+1)**2
  return int((t*(e-1)-B)%2)
 lo,hi=parity(d),parity(e)
 p,q=(d-lo)%2,hi
 a,b=min(d,h),min(e,l)
 upA=l*(a-(a-p)%2);upB=h*(b-(b-q)%2)
 lowA=l*p;lowB=h*q
 if max(lowA,lowB)>min(upA,upB) or lowA%2!=lowB%2:
  print('excluded',d,e,mult[0],l,h,'bounds',lowA,upA,lowB,upB)
