"""Exact local-mode and cut-capacity checks for the three named order-224 rows."""
from fractions import Fraction as F
from math import comb
from collections import Counter

ROWS=[(230,20,21,(4,15,23),(5,64,160),60)]
def evaluate(row):
 n,d,h,(a,b,c),mult,H=row
 assert c-h==2 and h>d and H>36
 assert sum(mult)==n-1 and sum(m*x for m,x in zip(mult,(a,b,c)))==H*h+(n-H)*d
 assert sum(m*x*x for m,x in zip(mult,(a,b,c)))==H*h*(h+1)+(n-H)*d*(d+1)
 z=F(b*c,n)
 diag=lambda x:x*x+x-(b+c)*x+b*c-z
 D,DL=diag(h),diag(d)
 E=int(D+2*h-b-c+z)
 N=int(D+z)
 V=max(E,N)+2
 off=d+h-b-c+z
 W=max(x for x in range(d) if (x-off)**2<=D*DL)
 delta=D+off-W
 upper=c*H*(n-H)//n
 kmax=min(upper//H,int(a*D/delta))
 B=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
 T0=F(h**3+3*h*h-B,2)
 print('row',row)
 print(f'cut_upper {upper}; some high k <= {kmax}; edge_cap {E}; nonedge_cap {N}; mixed_cap {W}; T0 {T0}; mixed_deficit {delta}')
 open_modes=[]
 for k in range(kmax+1):
  T=T0-F((h-d)*k,2)
  if T.denominator!=1:
   print(f'  k={k}: impossible triangle parity')
   continue
  m=h-k
  # Exceptional cases of rank <=7 have at most 28 high vertices in a component.
  # Type E8 is impossible by the integral-center argument.
  assert m>=12
  # The opposite pair of an attached vertex would have these same m neighbors.
  assert m>N
  cts=Counter()
  for A in range(1,(m+2)//2+1):
   B=m+2-A
   if B>V:
    cts['weight']+=1
    continue
   U=comb(A-1,2)+comb(B-1,2)+A-1
   if U<T-k*W:
    cts['high_triangle']+=1
    continue
   if (A-1)*max(0,E-k-(A-1))>a*D-k*delta:
    cts['small_side_deficit']+=1
    continue
   budget=0
   for J in (A,B):
    # If this host were to have attachments, an opposite pair would share J-2 highs.
    pure=J>N+2
    ch=max(0,J-(2 if pure else 3))
    side=(J-1)*min(k,E-ch)
    if pure:
     rmax=max(r for r in range(1,min(J,d,W+1)+1)
              if F(r)-F(r*r,J+1)<=c-d)
     side=min(side,k*(rmax-1))
    budget+=side
   if U+min(budget+comb(k,2),(budget+k*W)//2,k*W)<T:
    cts['mixed_triangle']+=1
    continue
   cts['open']+=1; open_modes.append((k,A,B))
  assert sum(cts.values())==(m+2)//2
  print(f'  k={k}: ordinary tests',dict(sorted(cts.items())))

 assert open_modes==[(5,4,14),(7,2,14),(7,3,13),(7,4,12),(7,5,11),
                     (9,1,13),(9,2,12),(9,4,10),(9,5,9),(9,6,8),(9,7,7)]
 print("First ordinary modes:",open_modes)
 left={1,2,3,4,5,6}
 for k,A,B in open_modes:
  if A==B==7:continue
  assert A in left and B not in left
 survivors=[]
 for k,A,B in open_modes:
  if A==B==7:
   survivors.append((k,A,B));continue
  rmax,smax=A-1,B-1
  pairs=[]
  for r in range(rmax+1):
   for s in range(smax+1):
    if r+s>W:continue
    norm=r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))
    if norm<=c-d:pairs.append((r,s))
  C=k*max((r+s for r,s in pairs),default=0)
  U=A-1;V=B-1
  lhs=U*min(k,E-(A-2));rhs=V*min(k,E-(B-2))
  C=min(C,min(lhs,k*max((r for r,s in pairs),default=0))+min(rhs,k*max((s for r,s in pairs),default=0)))
  high=comb(U,2)+comb(V,2)
  limit=high+min(C+comb(k,2),(C+k*W)//2,k*W)
  target=T0-F(k*(h-d),2)
  print("Bipartite norm test",k,A,B,limit,target)
  if limit>=target:survivors.append((k,A,B))
 assert survivors==[(7,2,14),(9,1,13),(9,7,7)]
 print("Refined ordinary modes:",survivors)


if __name__=='__main__':
 for row in ROWS: evaluate(row)

