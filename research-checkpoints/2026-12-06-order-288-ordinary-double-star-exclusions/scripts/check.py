import importlib.util
from fractions import Fraction as F
from math import comb
from pathlib import Path
import prelim as o
def profiles(A,B,t,W,N,q):
 for r in range(A):
  for s in range(B):
   if r+s>W or (r+1<A and r+1>N) or (s+1<B and s+1>N):continue
   if not t:
    x=B+r-s
    ok=x*(A+B-x)<=q*(A+B)
   else:
    ok=(r<=A-1-t and s>=t and r+B-1-s<=q-1)or(s<=B-1-t and r>=t and s+A-1-r<=q-1)
    half=A+B-t<=4*q and max(0,r-(A-1-t),s-(B-1-t))<=min(t,r,s)
    ok=ok or half
   if ok:yield r,s

def max_ones(k,profiles,A,B):
 def calc(P,A,B):
  D={0:0}
  for _ in range(k):
   X={}
   for x,y in D.items():
    for r,s in P:
     if x+r<=A:
      val=y+s
      if val>X.get(x+r,-1):X[x+r]=val
   D=X
  return max((x+min(y,B)for x,y in D.items()),default=-1)
 return min(calc(profiles,A,B),calc([(v,u)for u,v in profiles],B,A))

def run(row,allowed,bip):
 n,d,h,(a,b,c),mult,H=row
 z=F(b*c,n);q=c-d
 diag=lambda x:x*x+(1-b-c)*x+b*c-z
 D,DL=diag(h),diag(d)
 off=d+h-b-c+z
 W=max(i for i in range(d)if(i-off)**2<=D*DL)
 N=max(i for i in range(d+1)if(i-z)**2<=D*DL)
 E=int(D+2*h-b-c+z)
 Bh=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
 T0=F(h**3+3*h*h-Bh,2)
 live=[]
 for A,B in sorted(allowed):
  k=h+2-A-B
  kT=T0-F((h-d)*k,2)
  ts=[]
  vals=[0]if bip else range(A)
  for t in vals:
   if t and not any(tuple(sorted((A,x))) in allowed and tuple(sorted((B,x))) in allowed for x in range(1,60)):continue
   capA=(A-1)*(E-A+2)-t;capB=(B-1)*(E-B+2)-t
   if min(capA,capB)<0:continue
   TH=comb(A-1,2)+comb(B-1,2)+t
   P=list(profiles(A,B,t,W,N,q))
   u=max_ones(k,P,capA,capB)
   if u>=2*(kT-TH)-k*W:ts.append((t,u))
  if ts:live.append((k,A,B,ts))
 return sorted(live)
if __name__=='__main__':
 for row in o.ROWS:
  for bip in (0,1):
   A=o.get(row,bip);sz=len(A)
   for _ in range(10):
    L=run(row,A,bip);S={(m,n)for _,m,n,_ in L}
    if A==S:break
    A=S
   expect={(33,4,0):32,(33,4,1):20,(41,4,0):38,(41,4,1):26,
           (45,6,0):39,(45,6,1):26,(45,8,0):26,(45,8,1):16}
   assert len(L)==expect[row[1],row[3][0],bip]
   print(row,'bipartite only',bip,'input modes',sz,'retained',len(L),'modes',L,flush=True)
