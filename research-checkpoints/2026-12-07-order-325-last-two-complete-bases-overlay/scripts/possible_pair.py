from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
@lru_cache(None)
def opts(i,j,x,y):
 if not x or not y:return (F(0),)
 if i!=1 and x*y<0:return (F(-x*y,i+j),)
 n=j if x<0 or i==1 else i
 a,b=abs(x),abs(y)
 return tuple(F(t)-F(a*b,i+j)for t in range(max(0,a+b-n),min(a,b)+1))
@lru_cache(None)
def slot_range(i,j,A,B):
 out=set()
 for C in set(permutations(B)):
  S={F(0)}
  for a,b in zip(A,C,strict=True):
   S={x+y for x in S for y in opts(i,j,a,b)}
  out|=S
 return out
def pair(R,shapes,t,u,sg,pg):
 q,s,_=t;r,z,_=u
 a,b=s[-1],z[-1]
 cent=a*b/R if R else 0
 var=(3-q-(a*a/R if R else 0))*(3-r-(b*b/R if R else 0))
 bits=set()
 for A in sg:
  for B in pg:
   S={F(0)}
   for (i,j,_),sx,sy in zip(shapes,A,B,strict=True):
    S={x+y for x in S for y in slot_range(i,j,sx,sy)}
   bits|={g for g in (0,1)if any((g-u-cent)**2<=var for u in S)}
 return bits
