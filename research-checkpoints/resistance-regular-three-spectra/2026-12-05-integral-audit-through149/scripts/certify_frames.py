"""Rational-certificate finder and checker for Gram populations and neighborhoods."""
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import gcd,lcm
from pathlib import Path
from sys import argv

CASES={
 "192_57_58_2_x4":(2, 192, 57, 58, 4, 52, 60, 84, 108, 10752, 4, 1),
 "192_33_34_4_x4":(4, 192, 33, 34, 4, 28, 36, 36, 156, 3072, 4, 1),
 "192_57_58_2":(2, 192, 57, 58, 8, 48, 60, 32, 160, 2080, 1, 1),
 "192_55_56_2":(2, 192, 55, 56, 6, 48, 58, 88, 104, 4368, 2, 1),
 "192_52_54_2":(2, 192, 52, 54, 3, 48, 56, 101, 91, 2385, 1, 1),
 "192_51_54_2":(2, 192, 51, 54, 2, 48, 56, 68, 124, 2484, 1, 1),
 "192_49_50_2":(2, 192, 49, 50, 12, 36, 52, 36, 156, 3840, 4, 1),
 "192_45_46_2":(2, 192, 45, 46, 8, 36, 48, 128, 64, 1120, 1, 1),
 "192_44_45_2":(2, 192, 44, 45, 2, 40, 48, 172, 20, 1748, 1, 6),
 "192_43_45_2":(2, 192, 43, 45, 1, 40, 48, 87, 105, 1833, 1, 26),
 "192_41_42_3":(3, 192, 41, 42, 4, 36, 44, 84, 108, 5120, 4, 1),
 "192_39_40_3":(3, 192, 39, 40, 6, 32, 42, 76, 116, 936, 1, 1),
 "192_35_38_3":(3, 192, 35, 38, 4, 30, 40, 18, 174, 3744, 4, 1),
 "192_35_38_2":(2, 192, 35, 38, 4, 30, 40, 96, 96, 3744, 4, 1),
 "192_33_34_3":(3, 192, 33, 34, 8, 24, 36, 60, 132, 896, 2, 1),
 "192_33_34_2":(2, 192, 33, 34, 8, 24, 36, 116, 76, 896, 2, 1),
 "192_33_34_4":(4, 192, 33, 34, 8, 24, 36, 4, 188, 896, 2, 1),
 "192_29_30_4":(4, 192, 29, 30, 4, 24, 32, 112, 80, 560, 1, 1),
 "192_28_30_4":(4, 192, 28, 30, 3, 24, 32, 42, 150, 609, 1, 1),
 "192_27_30_4":(4, 192, 27, 30, 2, 24, 32, 8, 184, 660, 1, 3),
 "192_27_30_3":(3, 192, 27, 30, 2, 24, 32, 118, 74, 660, 1, 3),
 "192_21_22_5":(5, 192, 21, 22, 4, 16, 24, 84, 108, 240, 1, 1),
 "192_21_22_4":(4, 192, 21, 22, 4, 16, 24, 144, 48, 240, 1, 1),
 "192_20_22_4":(4, 192, 20, 22, 3, 16, 24, 74, 118, 273, 1, 1),
 "192_20_22_2":(2, 192, 20, 22, 3, 16, 24, 165, 27, 273, 1, 1),
 "192_20_21_2":(2, 192, 20, 21, 2, 16, 24, 76, 116, 308, 1, 14),
 "192_19_22_3":(3, 192, 19, 22, 2, 16, 24, 102, 90, 308, 1, 7),
 "192_19_21_2":(2, 192, 19, 21, 1, 16, 24, 39, 153, 345, 1, 18),
 "192_18_22_4":(4, 192, 18, 22, 1, 16, 24, 39, 153, 345, 1, 15),
 "192_17_18_5":(5, 192, 17, 18, 4, 12, 20, 68, 124, 512, 4, 1),
 "192_17_18_4":(4, 192, 17, 18, 4, 12, 20, 100, 92, 512, 4, 1),
 "192_17_18_3":(3, 192, 17, 18, 4, 12, 20, 132, 60, 512, 4, 1),
 "192_17_18_2":(2, 192, 17, 18, 4, 12, 20, 164, 28, 512, 4, 1),
 "190_42_43_3":(3, 190, 42, 43, 3, 38, 45, 50, 140, 1470, 1, 1),
 "190_33_36_3":(3, 190, 33, 36, 2, 30, 38, 66, 124, 1008, 1, 1),
 "189_56_60_1":(1, 189, 56, 60, 3, 51, 63, 12, 177, 2880, 1, 13),
 "189_52_54_2":(2, 189, 52, 54, 6, 45, 56, 32, 157, 5850, 3, 1),
 "189_50_52_2":(2, 189, 50, 52, 7, 42, 54, 35, 154, 1645, 1, 1),
 "189_46_47_2":(2, 189, 46, 47, 9, 36, 49, 89, 100, 3240, 3, 1),
 "189_37_40_3":(3, 189, 37, 40, 3, 33, 42, 2, 187, 3510, 3, 1),
 "187_31_32_2":(2, 187, 31, 32, 8, 22, 34, 96, 91, 364, 1, 1),
 "185_41_42_2":(2, 185, 41, 42, 2, 37, 45, 160, 25, 1505, 1, 7),
 "185_40_42_2":(2, 185, 40, 42, 1, 37, 45, 81, 104, 1584, 1, 25),
 "184_51_54_2":(2, 184, 51, 54, 4, 46, 56, 4, 180, 2184, 1, 1),
 "184_49_52_2":(2, 184, 49, 52, 2, 46, 54, 50, 134, 4576, 2, 1),
 "184_42_43_2":(2, 184, 42, 43, 2, 38, 46, 118, 66, 3168, 2, 7),
 "184_41_44_2":(2, 184, 41, 44, 2, 38, 46, 162, 22, 3168, 2, 1),
 "184_29_30_3":(3, 184, 29, 30, 5, 23, 32, 150, 34, 486, 1, 1),
 "184_27_30_3":(3, 184, 27, 30, 3, 23, 32, 52, 132, 580, 1, 1),
 "182_36_37_2":(2,182,36,37,7,28,39,146,36,672,1,1),
 '147X':(2,147,36,37,7,28,39,51,96,4704,7,1),
 '150A':(2,150,27,28,6,20,30,88,62,336,1,1),
 '150B':(3,150,27,28,6,20,30,32,118,336,1,1),
 '150C':(2,150,36,38,5,30,40,35,115,875,1,1),
 '150D':(2,150,37,38,6,30,40,78,72,816,1,1),
 '150E':(2,150,42,43,5,36,45,50,100,6200,5,1),
 '150F':(3,150,32,33,1,30,35,42,108,986,1,14),
 '150G':(4,150,21,22,5,15,24,16,134,950,5,1),
 '160_13_14_5':(5, 160, 13, 14, 2, 10, 16, 120, 40, 112, 1, 5),
 '160_23_26_3':(3, 160, 23, 26, 2, 20, 28, 46, 114, 936, 2, 6),
 '160_25_26_3':(3, 160, 25, 26, 4, 20, 28, 132, 28, 768, 2, 1),
 '160_25_26_4':(4, 160, 25, 26, 4, 20, 28, 36, 124, 768, 2, 1),
 '160_27_28_4':(4, 160, 27, 28, 2, 24, 30, 8, 152, 1232, 2, 1),
 '160_35_38_2':(2, 160, 35, 38, 2, 32, 40, 100, 60, 1140, 1, 1),
 '160_37_38_2':(2, 160, 37, 38, 8, 28, 40, 60, 100, 640, 1, 1),
 '160_43_46_2':(2, 160, 43, 46, 2, 40, 48, 4, 156, 1748, 1, 1),
 '160_45_46_2':(2, 160, 45, 46, 4, 40, 48, 88, 72, 1584, 1, 1),
 '180_21_22_4':(4, 180, 21, 22, 5, 15, 24, 64, 116, 190, 1, 1),
 '180_23_25_4':(4, 180, 23, 25, 2, 20, 27, 90, 90, 450, 1, 1),
 '180_24_25_4':(4, 180, 24, 25, 3, 20, 27, 176, 4, 408, 1, 1),
 '180_26_28_4':(4, 180, 26, 28, 1, 24, 30, 106, 74, 667, 1, 13),
 '180_27_28_2':(2, 180, 27, 28, 6, 20, 30, 148, 32, 1008, 3, 1),
 '180_27_28_3':(3, 180, 27, 28, 6, 20, 30, 92, 88, 1008, 3, 1),
 '180_27_28_4':(4, 180, 27, 28, 6, 20, 30, 36, 144, 1008, 3, 1),
 '180_30_31_4':(4, 180, 30, 31, 5, 24, 33, 28, 152, 2660, 5, 1),
 '180_37_38_3':(3, 180, 37, 38, 6, 30, 40, 52, 128, 2448, 3, 1),
 '180_38_43_2':(2, 180, 38, 43, 1, 36, 45, 104, 76, 1540, 1, 24),
 '180_39_40_3':(3, 180, 39, 40, 8, 30, 42, 12, 168, 748, 1, 1),
 '180_41_43_2':(2, 180, 41, 43, 4, 36, 45, 122, 58, 1312, 1, 1),
 '180_44_46_2':(2, 180, 44, 46, 3, 40, 48, 145, 35, 4995, 3, 1),
 '171A':(2,171,48,49,9,38,51,27,144,3654,3,1),
 '174A':(3,174,31,34,1,29,36,64,110,980,1,17),
 '175A':(3, 175, 27, 28, 5, 21, 30, 124, 51, 2000, 5, 1),
 '175B':(2, 175, 45, 48, 2, 42, 50, 60, 115, 1920, 1, 1),
 '175C':(2, 175, 46, 47, 5, 40, 49, 147, 28, 7700, 5, 1),
 '175D':(2, 175, 46, 48, 3, 42, 50, 89, 86, 1833, 1, 1),
 '176A':(3, 176, 19, 20, 4, 14, 22, 140, 36, 720, 4, 1),
 '176B':(2, 176, 25, 30, 2, 22, 32, 56, 120, 600, 1, 11),
 '176C':(2, 176, 49, 50, 4, 44, 52, 140, 36, 1920, 1, 1),
 '176D':(2, 176, 51, 53, 2, 48, 55, 13, 163, 2438, 1, 1),
 '168A':(4,168,25,26,6,18,28,20,148,264,1,1),
 '168B':(3,168,31,34,2,28,36,6,162,884,1,3),
 '168C':(3,168,32,33,7,24,35,36,132,476,1,1),
 '165A':(3,165,18,20,2,15,22,135,30,260,1,5),
 '165B':(5,165,19,20,3,15,22,60,105,228,1,1),
 '165C':(2,165,28,30,1,25,33,57,108,768,1,21),
 '165D':(2,165,29,30,2,25,33,112,53,713,1,1),
 '162A':(2, 162, 21, 25, 2, 18, 27, 62, 100, 400, 1, 10),
 '162B':(3, 162, 21, 25, 2, 18, 27, 12, 150, 400, 1, 10),
 '162C':(2, 162, 30, 34, 2, 27, 36, 71, 91, 850, 1, 1),
 '162D':(2, 162, 31, 34, 3, 27, 36, 76, 86, 792, 1, 1),
 '162E':(2, 162, 40, 43, 3, 36, 45, 34, 128, 1386, 1, 1),
 '162F':(4, 162, 23, 25, 4, 18, 27, 1, 161, 322, 1, 1),
 '162G':(4, 162, 24, 25, 3, 20, 27, 86, 76, 1224, 3, 1),
 '152A':(2,152,33,36,2,30,38,82,70,2016,2,1),
 '152B':(2,152,45,46,6,38,48,8,144,1344,1,1),
 '153A':(2,153,31,32,6,24,34,104,49,1512,3,1),
 '154A':(3,154,17,20,2,14,22,34,120,240,1,9),
 '154B':(3,154,19,20,4,14,22,96,58,180,1,1),
 '156A':(2,156,22,23,2,18,26,6,150,384,1,1),
 '148A':(2,148,33,35,4,28,37,61,87,792,1,1),
 '148B':(2,148,34,35,5,28,37,120,28,736,1,1),
 '148C':(2,148,40,42,2,37,44,42,106,1470,1,1),
 '147V':(4,147,18,19,3,14,21,79,68,198,1,1),
 '147W':(5,147,18,19,3,14,21,13,134,198,1,1),
 '147R':(3,147,18,19,3,14,21,145,2,198,1,1),
 '147Q':(3,147,16,19,1,14,21,83,64,260,1,13),
 '147S':(3,147,23,26,1,21,28,48,99,540,1,15),
 '147T':(3,147,25,26,3,21,28,138,9,450,1,1),
 '147U':(2,147,38,40,2,35,42,75,72,1320,1,1),
 '144K':(5,144,15,16,2,12,18,68,76,320,2,5),
 '144L':(4,144,21,22,2,18,24,88,56,352,1,1),
 '144M':(3,144,23,24,4,18,26,84,60,1232,4,1),
 '145P':(3,145,26,27,5,20,29,45,100,360,1,1),
}
def det(A):
 if not A:return 1
 if len(A)==1:return A[0][0]
 return sum((-1)**i*x*det([r[:i]+r[i+1:] for r in A[1:]]) for i,x in enumerate(A[0]))
def ip(a,b):return sum(x*y for x,y in zip(a,b))
def data(label,row):
 r,*_=CASES[label]
 s=list(map(int,row.split()))
 G=[s[r*i:r*(i+1)] for i in range(r)]
 D,cut,l,h=s[r*r:r*r+4]
 V=G+[s[i:i+r] for i in range(r*r+4,len(s),r)]
 W=[0]*cut+[1]*(r-cut)+[0]*l+[1]*h
 assert len(V)==len(W) and len(V)==r+l+h
 return G,D,V,W

def constraints(label,base,chosen=(),state=None,extra=None):
 r,n,d,e,x,y,z,lo,hi,S,F,mh=CASES[label]
 G,D,V,W=base
 if state is not None:
  V=[V[j] for j in state];W=[W[j] for j in state]
 K=len(V)
 must=[(mh if W[j] else 1) if j<r else 0 for j in range(K)]
 if extra:
  for j,a in extra.items():must[j]=a
 def row(fn,b):
  t={i:fn(v,i) for i,v in enumerate(V) if fn(v,i)}
  return t,b-sum(c*must[j] for j,c in t.items())
 E=[]
 for i,j in combinations_with_replacement(range(r),2):
  E.append(row(lambda v,k:v[i]*v[j],S*G[i][j]))
 for i in range(r):E.append(row(lambda v,k:v[i],0))
 E.append(row(lambda v,k:1-W[k],lo))
 E.append(row(lambda v,k:W[k],hi))
 U=[]
 if not chosen:return E,U,K
 A=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
 off=F*y*z//n
 nv=K*(1+len(chosen))+len(chosen)
 ub=[(lo,hi)[w] for w in W]+[e]*(K*len(chosen))+[e//2]*len(chosen)
 for s,i in enumerate(chosen):
  start=(s+1)*K;deg=(d,e)[W[i]]
  E.append(({start+j:1 for j in range(K)},deg))
  for a in range(r):E.append(({start+j:v[a] for j,v in enumerate(V) if v[a]},(deg-x)*V[i][a]))
  if (e-d)%2:
   m3=(x+y+z)*(deg*deg+deg)-(x*y+x*z+y*z)*deg+x*y*z-x*y*z//n
   B=m3-deg*(deg+1)**2
   E.append(({start+j:1 for j in range(K) if not W[j]}|{(1+len(chosen))*K+s:-2},(deg*(e-1)-B)%2))
  av=[ip(V[i],a) for a in A]
  for j,v in enumerate(V):
   U.append(({j:-1,start+j:1},must[j]-int(i==j)))
   c=ip(av,v)
   if c%(F*D)!=(-off%F)*D:
    ub[j]=ub[start+j]=0
   elif c< -off*D:
    U.append(({j:1,start+j:-1},-must[j]))
   elif (label in ('150F','165C') or label in ('147Q','147S','174A') and (W[i] or W[j])) and c<0:
    ub[start+j]=0
 U.extend(({j:1},b) for j,b in enumerate(ub))
 return E,U,nv

def verify(system,cert):
 E,U,n=system;rows=E+U
 t=[0]*n;b=0;used=set()
 for j,v in cert:
  assert j not in used and 0<=j<len(rows) and (j<len(E) or v>=0)
  used.add(j)
  z,a=rows[j];b+=v*a
  for i,p in z.items():t[i]+=p*v
 return b<0 and min(t)>=0

def find(system):
 import numpy as np
 from scipy.sparse import csr_matrix
 from scipy.optimize import linprog
 from sympy import Matrix
 E,U,n=system;rows=E+U
 X=[];Y=[];Z=[];b=[]
 for i,(v,y) in enumerate(rows):
  b.append(y)
  for j,a in v.items():X.append(i);Y.append(j);Z.append(a)
 D=csr_matrix((Z,(X,Y)),shape=(len(rows),n))
 def emit(ix,q):
  f=lcm(*(v.denominator for v in q))
  a=[int(v*f) for v in q]
  g=gcd(*a)
  if not g:return
  s=[(int(i),v//g) for i,v in zip(ix,a) if v]
  try:
   if verify(system,s):return s
  except AssertionError:
   return None
 for method in ('highs-ds',):
  obj=linprog(b,A_ub=-D.T,b_ub=[0]*n,bounds=[(-1,1)]*len(E)+[(0,1)]*len(U),method=method)
  if not obj.success or obj.fun>=-1e-8:continue
  ix=np.flatnonzero(np.abs(obj.x)>1e-9);z=obj.x[ix]
  for limit in (100,10000,1000000):
   q=[Fraction(float(v)).limit_denominator(limit) for v in z]
   if (s:=emit(ix,q)) is not None:return s
  A=D[ix,:]
  w=A.T.dot(z)
  active=np.flatnonzero(np.abs(w)<1e-7)
  m,p=Matrix(np.unique(A[:,active].T.toarray(),axis=0).tolist()).rref()
  q=[Fraction(float(v)).limit_denominator(1000000) for v in z]
  for i,j in enumerate(p):q[j]=-sum(Fraction(m[i,k])*q[k] for k in range(len(ix)) if k not in p)
  if (s:=emit(ix,q)) is not None:return s

def projection(label,base):
 from itertools import product
 r,*_=CASES[label]
 G,D,V,W=base
 _,_,_,_,_,_,_,lo,hi,S,F,mh=CASES[label]
 must=[(mh if W[i] else 1) for i in range(r)]
 Ns=[lo-sum(x for j,x in enumerate(must) if not W[j]),hi-sum(x for j,x in enumerate(must) if W[j])]
 for p in sorted(product((-1,0,1),repeat=r),key=lambda x:sum(map(abs,x))):
  if next((x for x in p if x),0)!=1:continue
  z=[ip(v,p) for v in V]
  M1=-ip(must,z[:r])
  M2=S*ip(p,z[:r])-ip(must,[x*x for x in z[:r]])
  I=[(min(a for a,w in zip(z,W) if w==t),max(a for a,w in zip(z,W) if w==t)) for t in (0,1)]
  if any(M1*sign>sign*sum(m*vw[j] for m,vw in zip(Ns,I)) for sign,j in ((-1,0),(1,1))):return p
  for t in map(sum,I):
   if M2-t*M1>sum(m*max(a*(a-t),b*(b-t)) for m,(a,b) in zip(Ns,I)):return p

@lru_cache
def proj_words(r):
 import numpy as np
 from itertools import product
 return np.array([p for p in product((-1,0,1),repeat=r)
                  if next((x for x in p if x),0)==1],dtype=np.int64)
def projection_fast(label,base):
 import numpy as np
 r,_,_,_,_,_,_,lo,hi,S,_,mh=CASES[label]
 G,D,V,W=base
 P=proj_words(r)
 z=np.array(V,dtype=np.int64)@P.T
 a=[z[np.array(W)==w].min(axis=0) for w in (0,1)]
 b=[z[np.array(W)==w].max(axis=0) for w in (0,1)]
 m=np.array([mh if W[i] else 1 for i in range(r)])
 g=z[:r]
 N=[lo-sum(m[i] for i in range(r) if not W[i]),hi-sum(m[i] for i in range(r) if W[i])]
 first=-m@g
 second=S*np.sum(P.T*g,axis=0)-m@(g*g)
 bad=(first<N[0]*a[0]+N[1]*a[1])|(first>N[0]*b[0]+N[1]*b[1])
 for t in range(2):
  p=a[t]+b[t]
  upper=sum(N[w]*np.maximum(a[w]*(a[w]-p),b[w]*(b[w]-p)) for w in range(2))
  bad|=second-p*first>upper
 hit=np.flatnonzero(bad)
 return P[hit[0]].tolist() if len(hit) else None

def projection_check(label,base,p):
 r,_,_,_,_,_,_,lo,hi,S,_,mh=CASES[label]
 G,D,V,W=base
 assert len(p)==r and all(type(t) is int for t in p)
 z=[ip(v,p) for v in V]
 a,b=[],[]
 for t in (0,1):
  zz=[q for q,w in zip(z,W) if w==t];a.append(min(zz));b.append(max(zz))
 m=[mh if W[i] else 1 for i in range(r)]
 N=[lo-sum(m[i] for i in range(r) if not W[i]),hi-sum(m[i] for i in range(r) if W[i])]
 first=-ip(m,z[:r])
 second=S*ip(p,z[:r])-sum(w*t*t for w,t in zip(m,z))
 if not sum(n*j for n,j in zip(N,a))<=first<=sum(n*j for n,j in zip(N,b)):return True
 for k in range(2):
  t=a[k]+b[k]
  if second-t*first>sum(n*max(u*(u-t),v*(v-t)) for n,u,v in zip(N,a,b)):return True
 return False

def main(label,path,mode):
 cnt=Counter()
 last=None
 if mode=='verify':lines=iter(open(argv[4]))
 for i,line in enumerate(open(path)):
  base=data(label,line)
  r=CASES[label][0]
  if mode=='verify':
   j,k,v=json.loads(next(lines));assert j==i and k in ("P","F","N","OPEN")
   if k=='P':assert projection_check(label,base,v)
   if k=='F':assert verify(constraints(label,base),v)
   if k=='N':assert verify(constraints(label,base,list(range(r))),v)
  else:
   if (v:=projection_fast(label,base)) is not None:k='P'
   elif (v:=find(constraints(label,base))) is not None:k='F'
   elif (v:=find(constraints(label,base,list(range(r))))) is not None:k='N'
   else:k='OPEN'
  if mode=='find':print(json.dumps((i,k,v),separators=(',',':')),flush=True)
  cnt[k]+=1;last=i
 summary={'cases':cnt,'rows':0 if last is None else last+1}
 if mode=='verify':assert json.loads(next(lines))==summary and next(lines,None) is None
 print(json.dumps(summary,separators=(',',':')),flush=True)
if __name__=='__main__':main(*argv[1:4])
