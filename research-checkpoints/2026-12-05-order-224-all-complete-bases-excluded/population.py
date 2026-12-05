from fractions import Fraction as F
from itertools import product
from math import comb
import json,sys
opts=((1,13),(1,15),(1,17),(2,12),(2,14),(2,16),(3,11),(3,13),(3,15),(4,10))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def combos(H=60,quota=6,i=0):
 if H==0:
  yield ();return
 for j in range(i,len(opts)):
  p,q=opts[j]
  if p*q<=H and p<=quota:
   for v in combos(H-p*q,quota-p,j):yield ((p,q),)+v
def local(p,q):
 # Entries: norm-square, high incidence, mixed triangles,
 # shared-low pair incidences for high pairs with same row and same column.
 yield (F(0),0,0,0,0)
 for r in range(1,min(p,25//q)+1):
  yield (F(r)-F(r*r,p+q),r*q,r*q*(q+r-2),r*comb(q,2),q*comb(r,2))
 for s in range(1,min(q,25//p)+1):
  yield (F(s)-F(s*s,p+q),s*p,s*p*(p+s-2),p*comb(s,2),s*comb(p,2))
def problem(parts):
 cols=set()
 for x in product(*(list(local(p,q)) for p,q in parts)):
  if sum(z[0] for z in x)>3:continue
  k=sum(z[1] for z in x)
  if k%2 or k>25:continue
  cols.add((1,*[a for z in x for a in (z[1],-z[2],z[3],z[4])]))
 b=[164]
 for p,q in parts:
  k=28-p-q;e=comb(p-1,2)+comb(q-1,2)
  b.extend((p*q*k,-p*q*(422-2*e-15*k),p*comb(q,2)*(20-q),q*comb(p,2)*(20-p)))
 C=sorted(cols);d=len(b)
 for j in range(len(parts)):
  for i in range(2+4*j,5+4*j):
   C.append(tuple(int(k==i) for k in range(d)))
 return C,b
def check(C,b,y):
 assert len(y)==len(b) and all(type(t) is int for t in y)
 assert dot(y,b)<0 and all(dot(y,x)>=0 for x in C)
def propose(C,b):
 import numpy as np
 from scipy.optimize import linprog
 r=linprog(np.array(b,float),A_ub=-np.array(C,float),b_ub=np.zeros(len(C)),bounds=[(-1,1)]*len(b),method='highs')
 if not r.success or r.fun>=-1e-10:return None
 h=[1+max(sum(abs(t) for t in c[1:]) for c in C)]+[1]*(len(b)-1)
 delta=-r.fun/(4*(abs(dot(h,b))+1))
 z=[float(u)+delta*v for u,v in zip(r.x,h)]
 for s in (10**3,10**5,10**7,10**9,10**11,10**13):
  y=[round(s*u) for u in z]
  if dot(y,b)<0 and all(dot(y,x)>=0 for x in C):return y
 return None
if __name__=='__main__':
 cert={}
 if len(sys.argv)>1:
  for t,y in json.load(open(sys.argv[1])):cert[tuple(tuple(c) for c in t)]=y
 res=[]
 for t in combos():
  C,b=problem(t); y=cert.pop(t,None) if len(sys.argv)>1 else propose(C,b)
  if y is not None:check(C,b,y);res.append((t,y))
  print(t,len(C),"EXCLUDED" if y is not None else "not excluded")
 if len(sys.argv)>1:assert not cert
 else:
  with open('witnesses.json','w') as f:json.dump(res,f,separators=(',',':'));f.write('\n')
