from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import Counter
T={}
for n in (15,*range(17,47)):
 for p in range(2,n):
  q=n-p
  if q<2:continue
  # A is the constant on a part of size p.
  for A in range(8,11):
   B=20-A
   K=[]
   for a,b in product(range(2,min(A,q)+1),range(2,min(B,p)+1)):
    if n==15 and (a,b)!=(q,p):continue
    x,y=A-a,B-b;l=x+y
    if l not in (3,5):continue
    F=comb(a-1,2)+comb(b-1,2)+x*(a-1)+y*(b-1)
    t=(161-l)//2
    extra=(3 if n==15 else 2)
    if F<=t<=F+extra*l+comb(l,2):K.append((a,b))
   w=Q(p*q,n)
   for pa in (0,1):
    L=[(a,b) for a,b in K if a%2==pa]
    if not L:continue
    m0=max(n-1,p*min(a for a,b in L),q*min(b for a,b in L),(17*(w-Q(36,85))).__ceil__())
    m1=min(156,p*q,p*max(a for a,b in L),q*max(b for a,b in L),(17*w).__floor__())
    if n==15:m0=max(m0,p*q)
    for m in range(m0,m1+1):
     if (m-p*pa)%2 or (m-q*(1-pa))%2:continue
     v=A*p+B*q-2*m
     assert v>=0
     r=n-1
     e=Q(n-(4 if n==15 else 3),n)*v
     # Global dimension bound using the largest possible rank (45).
     if e>108:continue
     a8=(8*p-m) if A==8 else 0
     if a8>36:continue
     T.setdefault((m,w,r,e,v,a8),[]).append((p,q,A,pa))
print('descriptors',len(T))
L=sorted(T);S=[]
def f(i,m,w,r,e,v,b8,J):
 if m==0:
  if e<=8*r-252:S.append(J)
  return
 for j in range(i,len(L)):
  a,b,c,d,t,u=L[j]
  if a>m:break
  if w+b+Q(m-a,17)<=Q(48,5) and r+c<=45 and e+d<=108 and v+t<=144 and b8+u<=36:
   f(j,m-a,w+b,r+c,e+d,v+t,b8+u,J+[L[j]])
f(0,156,Q(0),0,Q(0),0,0,[])
print('solutions',len(S),'rank histogram',Counter(sum(x[2] for x in s) for s in S))
assert len(T)==670 and not S
