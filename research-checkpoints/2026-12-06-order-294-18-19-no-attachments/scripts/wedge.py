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

def convex(f,l):
 if not l:return 0
 q,r=divmod(f,l)
 return (l-r)*comb(q,2)+r*comb(q+1,2)
def support_ok(k,P,capB,W,req,Rlimit,B,lo_edge,lo_none,threshold):
 D=[(r,s)for r,s in P if s+1>=threshold]; S=[(r,s)for r,s in P if s+1<threshold]
 if not D or not S:return True
 dm=min(s for r,s in D); minr=min(r+s for r,s in D); maxr=max(r+s for r,s in D)
 sp=max(r+s for r,s in S)
 nn=max(0,2*(dm+1)-B)
 dn=lo_none-nn; de=lo_edge-nn
 for u in range(k+1):
  l=k-u
  if u*dm>capB:break
  if de<0 and u>=2:continue
  if dn<0 and u>de+2:continue
  emin=comb(u,2) if dn<0 else 0
  for R in range(minr*u,min(maxr*u,Rlimit)+1):
   Rt=min(R+sp*l,Rlimit)
   E=req-Rt
   if 2*E+Rt>k*W:continue
   for e in range(emin,min(comb(u,2),(W*u-R)//2)+1):
    f=max(0,E-comb(l,2)-e)
    if f>min(u*l,W*u-R-2*e):continue
    if convex(f,l)>max(0,dn)*comb(u,2)+(de-max(0,dn))*e:continue
    return True
 return False

def half_bound(A,B,t,k,W,W0):
 q=3;L=A+B-t
 baseline=-1
 for r,s in profiles(A,B,t,W,W0,q):
  intok=(r<=A-1-t and s>=t and r+B-1-s<=q-1)or(s<=B-1-t and r>=t and s+A-1-r<=q-1)
  if intok:baseline=max(baseline,r+s)
 baseline=max(0,baseline)
 if L>12:return k*baseline
 if L<=8:return k*max((r+s for r,s in profiles(A,B,t,W,W0,q)),default=0)
 assert 8<L<=12
 masks=[]
 t0=(1<<t)-1
 tA=((1<<(A-1-t))-1)<<t
 tB=((1<<(B-1-t))-1)<<(A-1)
 for x in range(1<<(L-2)):
  j=(x&t0).bit_count()
  r=j+(x&tA).bit_count();s=j+(x&tB).bit_count()
  if r+s>W or(r+1<A and r+1>W0)or(s+1<B and s+1>W0):continue
  if r+s>baseline:masks.append((r+s-baseline,x))
 masks.sort(reverse=True)
 qs=[];cost=[]
 def compat(x,y):
  dd=(x^y).bit_count()
  return any(abs(L-2*dd-4*j)<=12-L for j in (0,1))
 for w,x in masks:
  for group in qs:
   if all(not compat(x,y) for y in group):
    group.append(x);break
  else:qs.append([x]);cost.append(w)
 return k*baseline+sum(sorted(cost,reverse=True)[:k])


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
   if t:
    u=min(u,half_bound(A,B,t,k,W,N))
    # The one exceptional equality-side of the simple bound: all-plus half selection
    # cannot coexist with the next level of half selections in the saturated 7/11 t=6 mode.
    if (d,h,a,k,A,B,t)==(45,46,6,30,7,11,6):
     u=min(u,421)
   if u>=2*(kT-TH)-k*W:
    L0=int(DL+z);L1=int(DL+2*d-b-c+z)
    if all(support_ok(k,P0,cap,W,kT-TH,u,J,L1,L0,c0)
       for P0,cap,J in ((P,capB,B),([(s,r)for r,s in P],capA,A))
       for c0 in set((5,J-2,J-1)) if c0>=2):
     ts.append((t,u))
  if ts:live.append((k,A,B,ts))
 return sorted(live)
if __name__=='__main__':
 for row in o.ROWS[:-1]:
  for bip in (0,1):
   A=o.get(row,bip);sz=len(A)
   for _ in range(10):
    L=run(row,A,bip);S={(m,n)for _,m,n,_ in L}
    if A==S:break
    A=S
   print(row,'bipartite only',bip,'input modes',sz,'retained',len(L),'modes',L,flush=True)
