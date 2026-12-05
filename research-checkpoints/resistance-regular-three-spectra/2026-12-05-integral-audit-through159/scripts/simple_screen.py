"""Exact simple-projector tests, including zero-supported degree classes."""
import re
from ast import literal_eval
from fractions import Fraction as Q
from math import isqrt
from sys import argv
def test(n,d,e,roots,m,h):
 S=sum(roots)
 for i,x in enumerate(roots):
  if m[i]!=1:continue
  y,z=[t for j,t in enumerate(roots) if j!=i]
  q=(Q(y*z,n))
  sign=1 if (x-y)*(x-z)>0 else -1
  a,b=[sign*(t*(t+1-y-z)+y*z-q) for t in (d,e)]
  assert min(a,b)>=0 and a+b>0
  if a and b:
   w=a/b;u,v=isqrt(w.numerator),isqrt(w.denominator)
   if (u*u,v*v)!=(w.numerator,w.denominator):return f'non-square ratio {w}'
   def can_sign(s):
    if (u*s)%v or abs(u*s//v)>h or (h-u*s//v)%2:return False
    t=-u*s//v
    count=[(n-h+s)//2,(n-h-s)//2,(h+t)//2,(h-t)//2]
    weight=[u,-u,v,-v]
    for k,N in enumerate(count):
     if not N:continue
     got=0;left=(d,d,e,e)[k]
     for v0,size in sorted(((a*(1 if weight[k]>0 else -1),b-(j==k)) for j,(a,b) in enumerate(zip(weight,count))),reverse=True):
      use=min(left,size);got+=use*v0;left-=use
     if got<((d,d,e,e)[k]-x)*abs(weight[k]):return False
    return True
   if not any(can_sign(s) for s in range(-(n-h),n-h+1,2)):
    return 'no sign balance with enough neighbor weight'
  else:
   N,t,B=(h,e,b) if not a else (n-h,d,a)
   if N%2:return 'odd support'
   if sign<0:continue
   if B>q and N>x:return 'all opposite pairs forced'
   c=q-B+2*t-y-z
   if (c<0 or c>x-2) and 2*(t-x)-(N//2-2)>q+B and t-x !=N//2-1:
    return 'no opposite edges but same-sign support would be a clique'
 return None

def records():
 for s in (open('SCREEN_13_150.out').read()+open('SCREEN_151_160.out').read()+open('SCREEN_161_180.out').read()).splitlines(keepends=True):
  a=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer (\(.*?\)) (\(.*?\)) (\d+)\n',s)
  if a:
   n,d,e=map(int,a.groups()[:3]);roots,m=map(literal_eval,a.groups()[3:5]);h=int(a.group(6))
   yield n,d,e,roots,m,h
if __name__=='__main__':
 for tpl in records():
  if tpl[0] in map(int,argv[1:]):print(tpl,test(*tpl) or 'RETAIN')
