import json
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path
from itertools import permutations
perm=[(p,tuple(sum(1<<p[i] for i in range(3) if m>>i&1)-1 for m in range(1,8))) for p in permutations(range(3))]
def shiftcap(v,k):
 t=13 if v>=26 else 14
 return k if t<k<=16 else t if k>=t else t-1
def force13(a,b):
 v=a+b
 if v<33:return False
 D=12*v-a*b
 z4=v-4*a;z3=v-3*a
 r4=16*D-z4*z4;r3=(v+9)*D-z3*z3
 u=(v-12)*D+z4*z3
 return r4<0 or r3<0 or (u>0 and u*u>r4*r3)
def markcap(n,a,b):
 v=a+b;L=5 if v<26 else 4;D=12*v-a*b
 C=L*L*a*a
 def forbid(j):return ((L-4+j)*v-2*L*L)*D+2*C>0
 if n<L-1 or ((4-L)*v+L*L)*D<C:return 0
 if forbid(0):return 1
 if forbid(1):return n//(L-1)
 if forbid(2):return n*(n-1)//((L-1)*(L-2))
 return 103
def kcap(d,n,b,k):
 v=b+3;L=5 if v<26 else 4
 t=L+9
 if d>min(b,13 if force13(3,b) else 16,shiftcap(v,k)) or d==15 and v>=33:return False
 if d>=L and d>k:return False
 if d==t and k-d>markcap(n,3,b):return False
 return True

def edge(d,e,b,k):
 v=b+3;L=4 if v>=26 else 5
 h=d+e-2;l=25-h
 if l<0 or d*e>145:return False
 def cost(d,k):
  if d<L:return l*(d-1)
  if k<d or (d>=L+10 and k!=d):return -100000
  u=min(d-1,L-1)
  c=l*u+min(l,k-d)*(min(d-1,9)-u)
  if v>=33 and d>=14:c=min(c,2*l+min(l,(d-1)//3))
  return c
 return comb(d-1,2)+comb(e-1,2)+cost(d,k)+cost(e,27-k)+comb(l,2)>=156+h

def spec(A,B,C,u,v,w):
 co=(1,-A-B-C,A*B+A*C+B*C-u*u-v*v-w*w,-(A*B*C+2*u*v*w-A*w*w-B*v*v-C*u*u))
 s=[x>0 for x in co if x]
 return sum(x!=y for x,y in zip(s,s[1:]))
def shapes(b,N,need):
 c=N-b
 MX=min(16,max(shiftcap(b+3,k) for p,k in need))
 if force13(3,b):MX=min(13,MX)
 R=[]
 for g in range(c//2+1):
  for d in range(c-2*g+1):
   for e in range(c-2*g-d+1):
    f=c-2*g-d-e
    if not g and (d>0)+(e>0)+(f>0)<2:continue
    p0,q0,r0=d+e+g,d+f+g,e+f+g
    if max(p0,q0,r0)>MX:continue
    m=d+e+f+g
    if m>b:continue
    for x in range(max(0,b-m-(MX-q0)-(MX-r0)),min(b-m,MX-p0)+1):
     A=x+p0
     for y in range(max(0,b-m-x-(MX-r0),A-q0),min(b-m-x,MX-q0)+1):
      z=b-m-x-y;B=y+q0;C=z+r0
      if min(z,C-B)<0:continue
      p=spec(168*(A-9)+21*x+24*(d+e)+28*g,168*(B-9)+21*y+24*(d+f)+28*g,
             168*(C-9)+21*z+24*(e+f)+28*g,24*d+28*g,24*e+28*g,24*f+28*g)
      n=(x,y,d,z,e,f,g); D=(A,B,C)
      if any(tuple(D[i] for i in q)==D and tuple(n[u] for u in z)<n for q,z in perm):continue
      for p0,k in need:
       if p0!=p:continue
       deg=(A,B,C);ell=27-k;L=4 if b+3>=26 else 5
       if not all(kcap(D,s,b,k) for D,s in zip(deg,(x,y,z))):continue
       if any(n[m-1] and ((m.bit_count()>=L and ell<m.bit_count()) or
                           (m.bit_count()==L-1 and ell<L-2) or
                           (m.bit_count()==L-2 and ell<L-3) or
                           not all(edge(deg[i],m.bit_count(),b,k)for i in range(3) if (m>>i)&1))
              for m in range(1,8)):continue
       R.append((b,p,N,k,n))
 return R
