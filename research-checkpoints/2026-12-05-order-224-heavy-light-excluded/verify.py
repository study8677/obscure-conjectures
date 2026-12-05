from fractions import Fraction as F
from math import comb,lcm
from itertools import product,combinations_with_replacement
import json,sys

def cases():
 E=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))
 for x in range(14):
  for y in range((14-x)//2+1):
   z=14-x-y
   yield ('even',x,y),(((14,14,16,16),tuple((S,n) for S,n in zip(E,(x,y,z,z,y,x+2)) if n)),),False
 yield ('even-cp',),(((14,14,16),(((0,1),6),((0,2),8),((1,2),8))),),True
 for r in range(1,16):
  a=tuple((S,n) for S,n in [((0,1,2),r),((0,),15-r),((1,),15-r),((2,),17-r)] if n)
  yield ('odd-mixed',r),(((13,),(((0,),13),)),((15,15,17),a)),False
 for t in combinations_with_replacement(range(16),4):
  T=sum(t)
  if any(not 1<=T-x<=15 for x in t):continue
  g=tuple((tuple(j for j in range(4) if j!=i),t[i]) for i in range(4) if t[i])
  g+=tuple(((i,),15-T+t[i]) for i in range(4) if 15-T+t[i])
  yield ('odd-equal',*t),(((15,15,15,15),g),),False

def comp_profiles(B,G):
 p=len(B);cats=[(i,j) for j,(S,n) in enumerate(G) for i in S]
 pres=set()
 for tail in product(range(1-p,p),repeat=p-1):
  x=(0,)+tail
  if any(max(x[i] for i in S)-min(x[i] for i in S)>1 for S,n in G):continue
  V=[]
  for j,(S,n) in enumerate(G):
   z=min(x[i] for i in S);U=tuple(i for i in S if x[i]==z+1)
   if U:V.append([(-n*z,n*z*z,n,U,n*len(U))])
   else:V.append([(-n*z+k,(n-k)*z*z+k*(1-z)**2,k,S,k*len(S))
                  for k in range(n+1) if 4*k*(n-k)<=12*n])
  def rec(j,L,N,W,m,v):
   if F(N)-F(W*W,L)>3:return
   if j==len(G):
    h=[0]*p;a={}
    for g,(t,U) in enumerate(v):
     for i in U:h[i]+=t;a[i,g]=t
    e=tuple(a.get(ij,0) for ij in cats)
    c=tuple(a.get((i,j),0)*(h[i]+len(v[j][1])-2) for i,j in cats)
    O=tuple(comb(y,2) for y in h)
    J=tuple(t*comb(len(U),2) for t,U in v)
    pres.add((F(N)-F(W*W,L),m,e+c+O+J));return
   size=G[j][1]
   for w,n,t,U,d in V[j]:
    if m+d<=24:rec(j+1,L+size,N+n,W-w,m+d,v+[(t,U)])
  rec(0,p,sum(a*a for a in x),sum(x),0,[])
 return sorted(pres)

def comp_rhs(B,G):
 cats=[(i,j) for j,(S,n) in enumerate(G) for i in S]
 x=[];t=[]
 for i,j in cats:
  S,n=G[j];A=len(S);k=28-A-B[i];e=comb(A-1,2)+comb(B[i]-1,2)
  x.append(n*k);t.append(-n*(422-15*k-2*e))
 v=[comb(b,2)*(20-b) for b in B]
 w=[n*comb(len(S),2)*(20-len(S)) for S,n in G]
 return x+t+v+w,[False]*len(x)+[True]*(len(t)+len(v)+len(w))

def system(comps,cp):
 P=[comp_profiles(*a) for a in comps]
 if cp:P.append([(F(0),0,(0,)),(F(9,4),8,(1,))])
 cols=set()
 for pp in product(*P):
  if sum(x[0] for x in pp)>3:continue
  k=sum(x[1] for x in pp)
  if k>24 or k%2:continue
  col=[1]
  for j,(B,G) in enumerate(comps):
   a=pp[j][2];t=sum(len(S) for S,n in G)
   col.extend(a[:t]);col.extend(-x for x in a[t:2*t]);col.extend(a[2*t:])
  if cp:col.extend(pp[-1][2])
  cols.add(tuple(col))
 rhs=[164];L=[False]
 for a in comps:
  x,y=comp_rhs(*a);rhs+=x;L+=y
 if cp:rhs.append(24);L.append(False)
 C=sorted(cols)+[tuple(int(i==j) for j in range(len(L))) for i,u in enumerate(L) if u]
 return C,rhs

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def valid(C,b,y):return len(y)==len(b) and all(type(z) is int for z in y) and dot(y,b)<0 and all(dot(y,c)>=0 for c in C)
def propose(C,b):
 import numpy as np
 from scipy.optimize import linprog
 z=linprog(np.array(b,float),A_ub=-np.array(C,float),b_ub=np.zeros(len(C)),bounds=[(-1,1)]*len(b),method='highs')
 if not z.success or z.fun>=-1e-7:return None
 h=[1+max(sum(abs(x) for x in a[1:]) for a in C)]+[0]*(len(b)-1)
 # Slack columns require strictly positive row perturbations as well.
 h[1:]=[1]*(len(b)-1)
 t=-z.fun/(4*(abs(dot(h,b))+1));u=[float(a)+t*c for a,c in zip(z.x,h)]
 for s in (10**3,10**5,10**7,10**9,10**11,10**13):
  w=[round(s*a) for a in u]
  if valid(C,b,w):return w
 return None
def main():
 mode=sys.argv[1];fname=sys.argv[2];filt=sys.argv[3] if len(sys.argv)>3 else ''
 cert={tuple(k):y for k,y in json.load(open(fname))} if mode=='verify' else {}
 out=[]
 for id,c,cp in cases():
  if filt and id[0]!=filt:continue
  C,b=system(c,cp)
  y=cert.pop(id,None) if mode=='verify' else propose(C,b)
  if y is not None:assert valid(C,b,y);out.append((id,y))
  print(id,len(C),'EXCLUDED' if y is not None else 'not excluded',flush=True)
 if mode=='verify':assert not cert
 else:
  with open(fname,'w') as f:json.dump(out,f,separators=(',',':'));f.write('\n')
if __name__=='__main__':main()
