from fractions import Fraction as F
from collections import Counter
from math import comb,ceil
from pathlib import Path
import json,re,sys

def tests(row):
 n,l,h,(a,b,c),mult,H=row
 D=n-H
 spec=((b,c),(a,c),(a,b))
 def dgram(deg,w,z):return n*(deg*deg+deg-(w+z)*deg+w*z)-w*z
 def codes(x,y,e=1):
  out=[]
  for w in range(min(x,y)+1-e):
   if all((n*(w-(x+y-p-q)*e)-p*q)**2<=dgram(x,p,q)*dgram(y,p,q) for p,q in spec):out.append(w)
  return out
 def opts(x,y,Nx,Ny):
  U,V=codes(x,x),codes(x,y)
  B=(a+b+c)*(x*x+x)-(a*b+a*c+b*c)*x+a*b*c*(1-F(1,n))
  out=[]
  for k in range(max(0,x-Nx+1),min(x,Ny)+1):
   if (x-k and not U) or (k and not V):continue
   mn=(x-k)*(min(U) if U else 0)+k*(min(V) if V else 0)
   mx=(x-k)*(max(U) if U else 0)+k*(max(V) if V else 0)
   T=F(x**3+3*x*x+(y-x)*k-B,2)
   if T.denominator!=1 or not (0<=T<=comb(x,2) and mn<=2*T<=mx):continue
   out.append(k)
  return out
 U,V=opts(l,h,D,H),opts(h,l,H,D)
 ub=min(H*D,c*H*D//n);lb=ceil(F(a*H*D,n))
 N=F(H*D,n)
 K=[]
 for x,y in ((l,l),(l,h),(h,h)):
  K.append([codes(x,y,e) for e in (0,1)])
 def moments(A,N,C):
  if not A:return
  if len(A)==1:return (N*A[0]**2,N*A[0]**2) if C==N*A[0] else None
  q=A[1]-A[0]
  assert A==list(range(A[0],A[-1]+1,q))
  t=C-N*A[0]
  if t<0 or C>N*A[-1] or t%q:return
  t//=q
  i,r=divmod(t,N)
  lo=(N-r)*(A[0]+i*q)**2+r*(A[0]+(i+1)*q)**2
  cap=len(A)-1
  i,r=divmod(t,cap)
  hi=i*A[-1]**2+(1 if r else 0)*(A[0]+r*q)**2+(N-i-(1 if r else 0))*A[0]**2
  return lo,hi
 def pairs_bound(codes,ct,edges):
  if not 0<=edges<=ct:return None
  if any(k and not possible for possible,k in zip(codes,(ct-edges,edges))):return None
  return [sum(k*f(A) for A,k in zip(codes,(ct-edges,edges)) if k) for f in (min,max)]
 ok=[]
 for C in range(lb,ub+1):
  if (l*D-C)%2 or (h*H-C)%2:continue
  lo=moments(U,D,C);hi=moments(V,H,C)
  if lo is None or hi is None:continue
  Tlo=max(lo[0]+hi[0],ceil((a+b)*C-a*b*N),ceil((b+c)*C-b*c*N))
  Thi=min(lo[1]+hi[1],int((a+c)*C-a*c*N))
  mx=pairs_bound(K[1],H*D,C)
  lh=pairs_bound(K[0],comb(D,2),(l*D-C)//2)
  hh=pairs_bound(K[2],comb(H,2),(h*H-C)//2)
  if any(x is None for x in (mx,lh,hh)):continue
  Tlo=max(Tlo,(l+h)*C-mx[1],2*(lh[0]-D*comb(l,2)+l*C),2*(hh[0]-H*comb(h,2)+h*C))
  Thi=min(Thi,(l+h)*C-mx[0],2*(lh[1]-D*comb(l,2)+l*C),2*(hh[1]-H*comb(h,2)+h*C))
  if Tlo%2!=2*C%2:Tlo+=1
  if Tlo<=Thi:ok.append(C)
 return U,V,lb,ub,ok
def parse(s):
 r=re.fullmatch(r'survivor (\d+) (\d+) (\d+) integer \((\d+), (\d+), (\d+)\) \((\d+), (\d+), (\d+)\) (\d+) : retain',s)
 if not r:return
 n,d,h,a,b,c,u,v,w,H=map(int,r.groups())
 return (n,d,h,(a,b,c),(u,v,w),H)
if __name__=='__main__':
 out=[]
 for s in Path(sys.argv[1]).read_text().splitlines():
  row=parse(s)
  if row:
   u,v,l,h,ok=tests(row)
   out.append([row,u,v,l,h,ok])
 for row,*rest in out:
  if not rest[-1]:print('EXCLUDED',row,*rest[:-1])
 print('total',len(out),'excluded',sum(not r[-1] for r in out))
